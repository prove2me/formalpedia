-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralMatched_caseI
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:44.058328+00:00
-- url     : https://prove2.me/submissions/3fe565b7-5a34-4ba4-b3e9-b5536abf50f8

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
import Mathlib.Topology.Algebra.Order.Field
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
import Theorems.hex_cd.hex_bf.Thm_OAI_DefocusingNLS_spectralRemote_matched_state_symbol
import Theorems.hex_26.hex_58.Thm_OAI_DefocusingNLS_spectralRemote_uniform_exponent
import Theorems.hex_38.hex_2e.Thm_OAI_DefocusingNLS_spectralTurning_boundary_systems
import Theorems.hex_c4.hex_52.Thm_OAI_DefocusingNLS_spectralTurning_outgoing_relative_bounds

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact evaluation of the circular polynomial residual and odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralCoefficient_decomposition (m : ℕ) (q v : ℂ) :
    oddPowerDerivative m q v=
      spectralDiagonalCoefficient m q*v+spectralCrossCoefficient m q*star v := by
  simp [oddPowerDerivative,spectralDiagonalCoefficient,spectralCrossCoefficient,smul_eq_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth exterior regularity of projected eigenfunctions

The C² angular coefficients satisfy a smooth first-order system away from
zero. The ODE regularity theorem supplies all higher derivatives.
-/

open Set
open scoped ContDiff

namespace DefocusingNLS

theorem harmonicRadialState_hasDerivAt (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta lam : ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialEigenpair a b m Q eta lam f g) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
        (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q r) r
        (harmonicRadialState f g r)) r := by
  have hfd := ((hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero r).hasDerivAt
  have hgd := ((hg.deriv' : ContDiff ℝ 1 (deriv g)).differentiable one_ne_zero r).hasDerivAt
  have hd := (((hf.differentiable (by norm_num) r).hasDerivAt.prodMk hfd).prodMk
    ((hg.differentiable (by norm_num) r).hasDerivAt.prodMk hgd))
  apply hd.congr_deriv
  obtain ⟨hp, hm⟩ := heq r hr
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hp ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) Complex.I * hp
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hm ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) -Complex.I * hm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFiniteUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward uniqueness on a finite radial annulus, used for regular spectral columns. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectral_zero_on_annulus (Z Z' : ℝ → E₄) (L R B : ℝ)
    (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Icc L R, HasDerivAt Z (Z' r) r)
    (hB : ∀ r ∈ Icc L R, ‖Z' r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  let V : ℝ → E₄ := fun t => Z (R-t)
  let V' : ℝ → E₄ := fun t => -Z' (R-t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (R-r)) : R-t ∈ Icc L R := by
    constructor <;> linarith [hr.1,ht.1,ht.2]
  have hc : ContinuousOn V (Icc 0 (R-r)) := hZ.comp
    (continuous_const.sub continuous_id).continuousOn hmem
  have hd : ∀ t ∈ Ico 0 (R-r), HasDerivWithinAt V (V' t) (Ici t) t := by
    intro t ht
    have hh := (hD (R-t) (hmem t ⟨ht.1,ht.2.le⟩)).scomp t ((hasDerivAt_id t).const_sub R)
    simpa only [V,V',Function.comp_def,neg_one_smul] using! hh.hasDerivWithinAt
  have hb : ∀ t ∈ Ico 0 (R-r), ‖V' t‖ ≤ B*‖V t‖+0 := by
    intro t ht
    simpa only [V,V',norm_neg,add_zero] using hB (R-t) (hmem t ⟨ht.1,ht.2.le⟩)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖V 0‖ ≤ 0 by simp [V,hz]) hb (R-r) ⟨by linarith [hr.2],le_rfl⟩
  have he : gronwallBound 0 B 0 (R-r)=0 := by
    by_cases hB0 : B=0 <;> simp [gronwallBound,hB0]
  rw [sub_zero,he] at h
  apply norm_le_zero_iff.mp
  simpa only [V,sub_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the regular four-component equation on an annulus away from zero. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem fourTerm_bound (k A B c u v w : ℂ) (M : ℝ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖-k*u+A*v+B*w-c*v‖ ≤ (‖k‖+‖A‖+‖B‖+‖c‖)*M := by
  calc
    _ ≤ (‖-k*u‖+‖A*v‖+‖B*w‖)+‖c*v‖ :=
      (norm_sub_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ = ‖k‖*‖u‖+‖A‖*‖v‖+‖B‖*‖w‖+‖c‖*‖v‖ := by simp only [norm_mul,norm_neg]
    _ ≤ ‖k‖*M+‖A‖*M+‖B‖*M+‖c‖*M := by gcongr
    _ = _ := by ring

theorem spectralRegularField_norm (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z : E₄) :
    ‖spectralRegularField d A B cp cm r Z‖ ≤ spectralRegularFieldBound d A B cp cm r*‖Z‖ := by
  have hpv := (norm_fst_le Z.1).trans (norm_fst_le Z)
  have hpd := (norm_snd_le Z.1).trans (norm_fst_le Z)
  have hmv := (norm_fst_le Z.2).trans (norm_snd_le Z)
  have hmd := (norm_snd_le Z.2).trans (norm_snd_le Z)
  have hp := fourTerm_bound ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)
    A B cp Z.1.2 Z.1.1 Z.2.1 ‖Z‖ hpd hpv hmv
  have hm := fourTerm_bound ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)
    (star A) (star B) cm Z.2.2 Z.2.1 Z.1.1 ‖Z‖ hmd hmv hpv
  simp only [norm_star] at hm
  have hb : 1 ≤ spectralRegularFieldBound d A B cp cm r := by
    unfold spectralRegularFieldBound
    linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),
      norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),
      norm_nonneg A,norm_nonneg B,norm_nonneg cp,norm_nonneg cm]
  apply max_le <;> apply max_le
  · exact hpd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · exact hp.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),norm_nonneg cm])
  · exact hmd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · have he : -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1=
      -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star A*Z.2.1+star B*Z.1.1-cm*Z.2.1 := by ring
    change ‖-((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1‖ ≤ _
    rw [he]
    exact hm.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),norm_nonneg cp])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HarmonicRadialNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero classical harmonic eigenmode cannot vanish on an origin interval. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalCircularField_regular (νp νm η : ℂ) (m : ℕ)
    (Q : ℂ) (r : ℝ) (Z : E₄) :
    spectralPhysicalCircularField νp νm η m Q r Z=
      spectralRegularField 11 (spectralDiagonalCoefficient m Q) (spectralCrossCoefficient m Q)
        (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralPhysicalCircularField,spectralRegularField] <;> ring

theorem spectralPhysicalCircularField_bounded_on (νp νm η : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (L R : ℝ) (hL : 0 < L) (hQ : ContinuousOn Q (Icc L R)) :
    ∃ C : ℝ, ∀ r ∈ Icc L R, ∀ Z : E₄,
      ‖spectralPhysicalCircularField νp νm η m (Q r) r Z‖ ≤ C*‖Z‖ := by
  have hr : ContinuousOn (fun r : ℝ => (r : ℂ)) (Icc L R) := Complex.continuous_ofReal.continuousOn
  have hn (r : ℝ) (hr : r ∈ Icc L R) : (r : ℂ) ≠ 0 := by exact_mod_cast (hL.trans_le hr.1).ne'
  have hk : ContinuousOn (fun r : ℝ => 11/(r : ℂ)) (Icc L R) := continuousOn_const.div hr hn
  have hi : ContinuousOn (fun r : ℝ => Complex.I*(r : ℂ)/2) (Icc L R) := by fun_prop
  have he : ContinuousOn (fun r : ℝ => η/(r : ℂ)^2) (Icc L R) :=
    continuousOn_const.div (hr.pow 2) (fun r hr => pow_ne_zero _ (hn r hr))
  have hD : ContinuousOn (fun r => spectralDiagonalCoefficient m (Q r)) (Icc L R) := by
    unfold spectralDiagonalCoefficient
    fun_prop
  have hC : ContinuousOn (fun r => spectralCrossCoefficient m (Q r)) (Icc L R) := by
    unfold spectralCrossCoefficient
    fun_prop
  have hb : ContinuousOn (fun r => spectralRegularFieldBound 11
      (spectralDiagonalCoefficient m (Q r)) (spectralCrossCoefficient m (Q r))
      (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r) (Icc L R) := by
    unfold spectralRegularFieldBound
    exact ((((((continuousOn_const.add (hk.add hi).norm).add (hk.sub hi).norm).add
      hD.norm).add hC.norm).add (continuousOn_const.sub he).norm).add
      (continuousOn_const.sub he).norm)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine ⟨C,fun r hr Z => ?_⟩
  rw [spectralPhysicalCircularField_regular]
  apply (spectralRegularField_norm 11 _ _ _ _ r Z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC r hr)

theorem harmonicRadialState_zero_of_zero (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (t : ℝ) (ht : 0 < t) (hz : harmonicRadialState f g t=0)
    (r : ℝ) (hr : 0 < r) : harmonicRadialState f g r=0 := by
  let Z := harmonicRadialState f g
  let A := spectralPhysicalCircularField (-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)
    (-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam) η m
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt Z (A (Q x) x (Z x)) x :=
    harmonicRadialState_hasDerivAt a b m Q f g η lam hf hg he x hx
  have hc : Continuous Z :=
    (hf.continuous.prodMk (hf.continuous_deriv (by norm_num))).prodMk
      (hg.continuous.prodMk (hg.continuous_deriv (by norm_num)))
  by_cases hrt : r ≤ t
  · obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q r t hr
      (hQ.mono (fun x hx => hr.trans_le hx.1))
    exact spectral_zero_on_annulus Z (fun x => A (Q x) x (Z x)) r t C hc.continuousOn
      (fun x hx => hd x (hr.trans_le hx.1)) (fun x hx => hC x hx (Z x)) hz r ⟨le_rfl,hrt⟩
  · have htr : t ≤ r := le_of_not_ge hrt
    obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q t r ht
      (hQ.mono (fun x hx => ht.trans_le hx.1))
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc.continuousOn
      (fun x hx => (hd x (ht.trans_le hx.1)).hasDerivWithinAt) hz
      (fun x hx => hC x ⟨hx.1,hx.2.le⟩ (Z x)) r ⟨htr,le_rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing Robin operator obtained from two value/derivative columns.
Only the nonzero value determinant is needed for the local construction. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTwoColumns_apply (u v z : ℂ × ℂ) :
    spectralTwoColumns u v z=z.1 • u+z.2 • v := rfl

theorem spectralValueInverse_apply_columns (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralValueInverse u v (spectralTwoColumns u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change (a*d-c*b)⁻¹*((x*a+y*b)*d+(x*c+y*d)*(-b))=x
    field_simp [h]
    ring
  · change (a*d-c*b)⁻¹*((x*a+y*b)*(-c)+(x*c+y*d)*a)=y
    field_simp [h]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialDefect
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact transverse defect of the outgoing value plane

The two-channel second-order equation gives a closed first-order equation
for `U' - A U` whenever `A` satisfies its Riccati identity. This is the
starting point for excluding a transverse component using the actual
top-derivative L² bound.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPair_fst_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).1) v.1 r :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

theorem homogeneousPair_snd_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).2) v.2 r :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A power lower bound for a nonzero transverse radial defect

The large imaginary diagonal in the radial equation does not enter this
energy estimate. An integrable `O(r⁻³)` perturbation only changes the
positive lower-bound constant, not the radial power.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPairEnergy_nonneg (w : V) : 0 ≤ homogeneousPairEnergy w := by
  unfold homogeneousPairEnergy
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem homogeneousPairEnergy_eq_norms (w : V) :
    homogeneousPairEnergy w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  simp only [homogeneousPairEnergy, Complex.normSq_eq_norm_sq]

theorem homogeneousPairEnergy_lower (w : V) : ‖w‖ ^ 2 ≤ homogeneousPairEnergy w := by
  rw [Prod.norm_def, homogeneousPairEnergy_eq_norms]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖w.1‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖w.2‖]

theorem homogeneousPairEnergy_upper (w : V) : homogeneousPairEnergy w ≤ 2 * ‖w‖ ^ 2 := by
  rw [homogeneousPairEnergy_eq_norms]
  have h₁ := (sq_le_sq₀ (norm_nonneg w.1) (norm_nonneg w)).2 (norm_fst_le w)
  have h₂ := (sq_le_sq₀ (norm_nonneg w.2) (norm_nonneg w)).2 (norm_snd_le w)
  linarith

theorem homogeneousPairReal_bound (u v : V) :
    |homogeneousPairReal u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  calc
    |homogeneousPairReal u v| ≤ ‖star u.1 * v.1 + star u.2 * v.2‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖star u.1 * v.1‖ + ‖star u.2 * v.2‖ := norm_add_le _ _
    _ = ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by simp only [norm_mul, norm_star]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
      (mul_le_mul (norm_fst_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem homogeneousComplexNormSq_hasDerivAt {u : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hu : HasDerivAt u v r) :
    HasDerivAt (fun t => Complex.normSq (u t)) (2 * (star (u r) * v).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu.star.mul hu)
  convert! h using 1
  · ext t
    simp [Complex.normSq_apply, Complex.mul_re]
  · simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

theorem homogeneousPairEnergy_hasDerivAt {w : ℝ → V} {v : V} {r : ℝ}
    (hw : HasDerivAt w v r) :
    HasDerivAt (fun t => homogeneousPairEnergy (w t))
      (2 * homogeneousPairReal (w r) v) r := by
  convert! (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_fst_hasDerivAt hw)).add
    (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_snd_hasDerivAt hw)) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [homogeneousPairReal, Complex.add_re]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Logarithmic bounds for the actual radial ODE coefficient recurrence

Differentiation in logarithmic radius preserves an exponential order. This
small calculus is used for the finite recurrence of high radial derivatives.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

namespace HasLogJetBound

variable {σ τ : ℝ} {f g : ℝ → A}

theorem mono (hf : HasLogJetBound σ f) (hστ : σ ≤ τ) : HasLogJetBound τ f := by
  refine ⟨hf.smooth, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hστ ht0)) hC)

theorem const (c : A) : HasLogJetBound 0 (fun _ : ℝ => c) := by
  refine ⟨⟨0, contDiffOn_const⟩, ?_⟩
  intro k
  refine ⟨‖c‖, norm_nonneg _, Filter.Eventually.of_forall ?_⟩
  intro t
  by_cases hk : k = 0
  · subst k
    simp
  · simp [iteratedDeriv_const, hk]

theorem exponential (σ : ℝ) (c : A) :
    HasLogJetBound σ (fun t : ℝ => Real.exp (σ * t) • c) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (σ * t) • c) :=
    (contDiff_const.mul contDiff_id).exp.smul contDiff_const
  have hd (k : ℕ) : iteratedDeriv k (fun t : ℝ => Real.exp (σ * t) • c) =
      fun t => σ ^ k • (Real.exp (σ * t) • c) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        funext t
        have hh := ((((hasDerivAt_id t).const_mul σ).exp).smul_const c).const_smul (σ ^ k)
        change HasDerivAt (fun s : ℝ => σ ^ k • (Real.exp (σ * s) • c)) _ t at hh
        rw [hh.deriv]
        simp only [id_eq, mul_one, smul_smul, pow_succ]
        congr 1
        ring
  refine ⟨⟨0, hs.contDiffOn⟩, ?_⟩
  intro k
  refine ⟨‖σ‖ ^ k * ‖c‖, mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _),
    Filter.Eventually.of_forall ?_⟩
  intro t
  rw [hd]
  simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by ring)

theorem neg (hf : HasLogJetBound σ f) : HasLogJetBound σ (fun t => -f t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.neg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  exact ⟨C, hC, by simpa only [iteratedDeriv_fun_neg, norm_neg] using hb⟩

theorem add (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t + g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.add hMg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  obtain ⟨D, hD, hd⟩ := hg.bound k
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hb, hd, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_add
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans ((add_le_add ht hu).trans_eq (by ring))

theorem sub (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem deriv (hf : HasLogJetBound σ f) : HasLogJetBound σ (deriv f) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.deriv_of_isOpen isOpen_Ioi (by simp)⟩, ?_⟩
  intro k
  simpa only [← iteratedDeriv_succ'] using hf.bound (k + 1)

end HasLogJetBound

namespace HasLogJetBound

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {σ τ : ℝ} {f g : ℝ → R}

theorem mul (hf : HasLogJetBound σ f) (hg : HasLogJetBound τ g) :
    HasLogJetBound (σ + τ) (fun t => f t * g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.mul hMg⟩, ?_⟩
  intro k
  choose C hC hb using hf.bound
  choose D hD hd using hg.bound
  let K := ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : R)‖ * C i * D (k - i)
  refine ⟨K, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hC i)) (hD _)), ?_⟩
  have hfb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv i f t‖ ≤ C i * Real.exp (σ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hb i)
  have hgb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv (k - i) g t‖ ≤ D (k - i) * Real.exp (τ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hd (k - i))
  filter_upwards [hfb, hgb, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_mul
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        (‖(k.choose i : R)‖ * C i * D (k - i)) * Real.exp ((σ + τ) * t) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul (ht i hi) (hu i hi) (norm_nonneg _)
        (mul_nonneg (hC _) (Real.exp_pos _).le)
      have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (k.choose i : R))
      apply ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      convert hh using 1
      · ring
      · rw [add_mul, Real.exp_add]
        ring
    _ = K * Real.exp ((σ + τ) * t) := by rw [← Finset.sum_mul]

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear maps and polynomial operations on logarithmic jet bounds

These operations apply the checked scalar jet bounds to the two-channel
coefficient matrices of the original radial equation.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

namespace HasLogJetBound

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {σ : ℝ} {f : ℝ → A}

theorem map (hf : HasLogJetBound σ f) (L : A →L[ℝ] B) :
    HasLogJetBound σ (fun t => L (f t)) := by
  obtain ⟨T, hT⟩ := hf.smooth
  refine ⟨⟨T, L.contDiff.comp_contDiffOn hT⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop T] with t ht hTt
  have hs := (hT t hTt).contDiffAt (Ioi_mem_nhds hTt)
  have hh := L.norm_iteratedFDeriv_comp_left hs (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Function.comp_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring))

theorem conj {g : ℝ → ℂ} (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => star (g t)) := by
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply] using
    hg.map Complex.conjCLE.toContinuousLinearMap

theorem const_mul {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (c : ℂ) :
    HasLogJetBound σ (fun t => c * g t) := by
  simpa only [zero_add] using (HasLogJetBound.const c).mul hg

theorem pow {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (m : ℕ) :
    HasLogJetBound ((m : ℝ) * σ) (fun t => (g t) ^ m) := by
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using HasLogJetBound.const (1 : ℂ)
  | succ m ih =>
      have he : ((m + 1 : ℕ) : ℝ) * σ = (m : ℝ) * σ + σ := by push_cast <;> ring
      simpa only [he, pow_succ] using ih.mul hg

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual radial coefficients satisfy the finite Euler-row bounds

In logarithmic radius, the normalized profile contributes bounded jets.
The sole growing coefficient is the explicit Schrödinger diagonal.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem HasLogJetBound.spectralDiagonal {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralDiagonalCoefficient m (q t)) := by
  have hp := ((hq.pow m).mul (hq.conj.pow m)).const_mul (m + 1)
  have he : (m : ℝ) * σ + (m : ℝ) * σ = 2 * (m : ℝ) * σ := by ring
  simpa only [spectralDiagonalCoefficient, he, Nat.cast_add, Nat.cast_one, mul_assoc] using hp

theorem HasLogJetBound.spectralCross {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) (hm : 1 ≤ m) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralCrossCoefficient m (q t)) := by
  have hp := ((hq.pow (m + 1)).mul (hq.conj.pow (m - 1))).const_mul m
  have he : ((m + 1 : ℕ) : ℝ) * σ + ((m - 1 : ℕ) : ℝ) * σ = 2 * (m : ℝ) * σ := by
    rw [Nat.cast_add, Nat.cast_sub hm]
    push_cast
    ring
  simpa only [spectralCrossCoefficient, he, mul_assoc] using hp

theorem radialExteriorCanonical_logJetBound (ν b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (hb : b ≠ 0) :
    HasLogJetBound 0 (fun t => (radialExteriorCanonical ν m b L t).1) := by
  refine ⟨⟨L, radialExteriorODE_position_contDiffOn ν m _ L
    (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2)⟩, ?_⟩
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    radialExteriorCanonical_derivatives_bounded ν b m L hX hb k

theorem homogeneousPhysicalProfile_logJetBound (ν : ℂ) (q : ℝ → ℂ)
    (hq : HasLogJetBound 0 q) :
    HasLogJetBound ν.re (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
  obtain ⟨L, hL⟩ := hq.smooth
  refine ⟨⟨L, (radial_complexExp_contDiff ν).contDiffOn.mul hL⟩, ?_⟩
  apply radial_logarithmic_product_bound ν q L hL
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using hq.bound k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinPlane
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Robin condition is precisely the two-column outgoing plane whenever
the value columns are invertible. -/

namespace DefocusingNLS

theorem spectralTwoColumns_apply_inverse (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralTwoColumns u v (spectralValueInverse u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*a+((a*d-c*b)⁻¹*(x*(-c)+y*a))*b=x
    field_simp [h]
    ring
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*c+((a*d-c*b)⁻¹*(x*(-c)+y*a))*d=y
    field_simp [h]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded normalized inverse for the actual outgoing value matrix

The two physical channel factors have the same modulus. Consequently
conjugation by their diagonal does not enlarge an operator norm. No
derivative of the inverse matrix is used in the high-derivative estimate.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousTwoColumns_norm (u v : V) :
    ‖spectralTwoColumns u v‖ ≤ ‖u‖ + ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [spectralTwoColumns_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖w‖ * ‖u‖ + ‖w‖ * ‖v‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
    _ = _ := by ring

theorem homogeneousDiagonal_apply (a b : ℂ) (w : V) :
    homogeneousDiagonal a b w = (a * w.1, b * w.2) := by
  apply Prod.ext <;>
    simp only [homogeneousDiagonal, spectralTwoColumns_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add, mul_comm]

theorem homogeneousDiagonal_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (w : V) :
    ‖homogeneousDiagonal a b w‖ = ρ * ‖w‖ := by
  rw [homogeneousDiagonal_apply]
  simp only [Prod.norm_def, norm_mul, ha, hb]
  exact (mul_max_of_nonneg _ _ hρ).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUniformRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed sufficiently high expansion order gives a uniformly bounded
weighted remainder for the canonical profiles along the singular limit. -/

open Polynomial Set Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorCanonical_uniform_remainder
    (ν m : ℕ → ℂ) (ν₀ m₀ : ℂ)
    (hν : Tendsto ν atTop (𝓝 ν₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (δ L : ℝ) (hδ : 0 < δ) (hsmall : ‖m₀‖+2*δ < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (ν n) n (m n) L)
    (j : ℕ) (hj : radialExteriorMatrixBound ν₀ < 2*(j : ℝ)) :
    ∃ T C : ℝ, 0 ≤ T ∧ L ≤ T ∧ 0 ≤ C ∧
      ∃ v : ℕ → ℝ →ᵇ ℂ × ℂ, ∃ w : ℝ →ᵇ ℂ × ℂ,
        Tendsto v atTop (𝓝 w) ∧ (∀ n, ‖v n‖ ≤ C) ∧
        ∀ᶠ n in atTop, ∀ t, T ≤ t →
          ‖(radialExteriorCanonical (ν n) n (m n) L t).1‖ ≤ ‖m₀‖+δ ∧
          ‖radialExteriorPolynomialFunction (radialExteriorExpansion (ν n) n (m n) j) t‖ ≤ ‖m₀‖+δ ∧
          radialExteriorCanonical (ν n) n (m n) L t=
            radialPolynomialJet (radialExteriorExpansion (ν n) n (m n) j) t+
              radialExteriorUnweight (2*(j : ℝ)) (v n) t := by
  let κ : ℝ := 2*(j : ℝ)
  have hκ0 : 0 < κ := (radialExteriorMatrixBound_pos ν₀).trans hj
  have hm01 : ‖m₀‖ < 1 := by linarith
  have hB : Tendsto (fun n => radialExteriorMatrixBound (ν n)) atTop
      (𝓝 (radialExteriorMatrixBound ν₀)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hν
  have hmargin : ∀ᶠ n in atTop, radialExteriorMatrixBound (ν n)+
      radialExteriorCutoffRate n m₀ δ < κ := by
    have hh := hB.add (radialExteriorCutoffRate_tendsto m₀ δ hδ.le hsmall)
    rw [add_zero] at hh
    exact hh.eventually (gt_mem_nhds hj)
  let P := fun n => radialExteriorExpansion (ν n) n (m n) j
  let Q := radialFreeExpansion ν₀ m₀ j
  obtain ⟨T,hT,R,R₀,hR,_hR₀,hr⟩ :=
    exists_radialExterior_bounded_residual_family ν m ν₀ m₀ hν hm hm01 j
  let f : ℕ → ℝ → ℂ := fun n => boundedRadialPolynomialAfter T (P n)
  let r := fun n => boundedRadialResidualAfter T (R n)
  obtain ⟨v,w,hvw,_,_,hv⟩ := exists_radialExterior_convergent_corrections κ ν ν₀ m₀ δ hν
    hδ.le hsmall hj f (fun n => (boundedRadialPolynomialAfter T (P n)).continuous) r (boundedRadialResidualAfter T R₀) hr
  let Z := fun n t => radialPolynomialJet (P n) t+radialExteriorUnweight κ (v n) t
  let Z₀ := fun t => radialPolynomialJet Q t+radialExteriorUnweight κ w t
  have hZ : TendstoUniformlyOn Z Z₀ atTop (Ici (0 : ℝ)) :=
    radialExterior_corrected_jet_uniform_limit κ hκ0.le ν m ν₀ m₀ hν hm hm01 j v w hvw
  have hZ₀lim : Tendsto Z₀ atTop (𝓝 (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using
      radialExterior_corrected_jet_tendsto κ hκ0 Q w
  have hP : TendstoUniformlyOn (fun n => radialPolynomialJet (P n)) (radialPolynomialJet Q)
      atTop (Ici (0 : ℝ)) := radialPolynomialJet_uniform_limit P Q j
    (Eventually.of_forall (fun _ => radialExteriorExpansion_degree _ _ _ _))
    (radialFreeExpansion_degree _ _ _) (fun k _ =>
      radialExteriorExpansion_coefficient_limit ν m ν₀ m₀ hν hm hm01 j k)
  have hQlim : Tendsto (radialPolynomialJet Q) atTop (𝓝 (m₀,0)) := by
    simpa only [Q,radialFreeExpansion_constant] using radialPolynomialJet_tendsto Q
  obtain ⟨SP,_,hSP⟩ := radial_uniform_tail_near_limit (fun n => radialPolynomialJet (P n))
    (radialPolynomialJet Q) (m₀,0) δ hδ hP hQlim
  obtain ⟨SF,_,hSF⟩ := radial_uniform_tail_near_limit Z Z₀ (m₀,0) δ hδ hZ hZ₀lim
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto v hvw).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (v 0)).trans (hC _ (mem_range_self 0))
  let S := max L (max T (max SP SF))
  have hSL : L ≤ S := le_max_left _ _
  have hST : T ≤ S := (le_max_left T _).trans (le_max_right L _)
  have hSSP : SP ≤ S := (le_max_left SP SF).trans
    ((le_max_right T _).trans (le_max_right L _))
  have hSSF : SF ≤ S := (le_max_right SP SF).trans
    ((le_max_right T _).trans (le_max_right L _))
  refine ⟨S,C,hT.trans hST,hSL,hC0,v,w,hvw,(fun n => hC _ (mem_range_self n)),?_⟩
  have hmB : ∀ᶠ n in atTop, ‖m n‖ ≤ ‖m₀‖+2*δ :=
    (hm.norm.eventually (gt_mem_nhds (by linarith : ‖m₀‖ < ‖m₀‖+2*δ))).mono
      (fun _ h => h.le)
  filter_upwards [hX,hv,hSP,hSF,hmargin,hmB] with n hXn hvn hpn hfn hmn hmb t ht
  have hcZ : Continuous (Z n) := continuous_radialExterior_polynomialCorrection _ _ _
  have hdZ : ∀ t, S ≤ t → HasDerivAt (Z n) (radialExteriorODEField (ν n) n t (Z n t)) t := by
    intro t ht
    have hpn' : ‖radialExteriorPolynomialFunction (P n) t-m₀‖ ≤ δ :=
      ((norm_fst_le (radialPolynomialJet (P n) t-(m₀,0))).trans_lt
        (hpn t (hSSP.trans ht))).le
    have hfn' : ‖(Z n t).1-m₀‖ ≤ δ :=
      ((norm_fst_le (Z n t-(m₀,0))).trans_lt (hfn t (hSSF.trans ht))).le
    have hd := radialExterior_tail_cutoff_removal (ν n) m₀ n j δ T (P n) (R n)
      (hR n) (v n) t (hST.trans ht) hpn' hfn' (hvn.2.2 t)
    exact hd.1.prodMk hd.2
  have hexp : HasRadialOutgoingExpansion (ν n) n (m n) (Z n) := by
    refine ⟨j,v n,S,?_,fun _ _ => rfl⟩
    have hrate : (2*(n : ℝ)+1)*‖m n‖^(2*n) ≤ radialExteriorCutoffRate n m₀ δ := by
      unfold radialExteriorCutoffRate
      have hb : 0 ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by positivity
      calc
        (2*(n : ℝ)+1)*‖m n‖^(2*n) ≤ (2*(n : ℝ)+1)*(‖m₀‖+2*δ)^(2*n) := by gcongr
        _ ≤ _ := by nlinarith
    exact (add_le_add le_rfl hrate).trans_lt hmn
  obtain ⟨hc,he,hd⟩ := radialExteriorCanonical_spec hXn
  have heq := radialExterior_outgoing_unique (ν n) n (m n) S _ (Z n) hc hcZ
    (fun t ht => (hd t (hSL.trans ht)).2) hdZ he hexp t ht
  refine ⟨?_,?_,heq⟩
  · rw [heq]
    have hb := (norm_fst_le (Z n t-(m₀,0))).trans_lt (hfn t (hSSF.trans ht))
    change ‖(Z n t).1-m₀‖ < δ at hb
    calc
      ‖(Z n t).1‖ ≤ ‖(Z n t).1-m₀‖+‖m₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((Z n t).1-m₀) m₀
      _ ≤ ‖m₀‖+δ := by linarith
  · have hb := (norm_fst_le (radialPolynomialJet (P n) t-(m₀,0))).trans_lt
      (hpn t (hSSP.trans ht))
    change ‖radialExteriorPolynomialFunction (P n) t-m₀‖ < δ at hb
    calc
      ‖radialExteriorPolynomialFunction (P n) t‖ ≤
          ‖radialExteriorPolynomialFunction (P n) t-m₀‖+‖m₀‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (radialExteriorPolynomialFunction (P n) t-m₀) m₀
      _ ≤ ‖m₀‖+δ := by linarith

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSubunitCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform decay of the actual two spectral potential coefficients on the
exterior subunit annulus. The polynomial factor in the power is retained. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate

theorem spectralCoefficient_norm_sum (m : ℕ) (hm : 1 ≤ m) (q : ℂ) :
    ‖spectralDiagonalCoefficient m q‖+‖spectralCrossCoefficient m q‖=
      (2*(m : ℝ)+1)*‖q‖^(2*m) := by
  rw [spectralDiagonalCoefficient_norm,spectralCrossCoefficient_norm m hm]
  ring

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Liouville transform used at unbounded spectral parameters. -/

open Set Filter Topology
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFactor_norm (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r‖ = r ^ (11 / 2 : ℝ) := by
  rw [homogeneousSpectralLocalizationFactor, Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_re, pow_two]
  ring

theorem homogeneousSpectralLocalizationFactor_hasDerivAt (h r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationFactor h)
      (homogeneousSpectralLocalizationFactor h r * homogeneousSpectralLocalizationSlope h r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul (11 / 2 : ℂ)
  have hpoly := (((hasDerivAt_id r).ofReal_comp.pow 2).const_mul ((h : ℂ) * Complex.I)).div_const 8
  have hd := (hlog.add hpoly).cexp
  refine hd.congr_deriv (Eq.symm ?_)
  · dsimp only [homogeneousSpectralLocalizationFactor, homogeneousSpectralLocalizationSlope, id_eq,
      Pi.add_apply, Pi.pow_apply]
    push_cast
    field_simp [hr.ne']
    ring

theorem homogeneousSpectralLocalizationSlope_hasDerivAt (h r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationSlope h)
      (homogeneousSpectralLocalizationSlopeDeriv h r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv := ((hasDerivAt_id r).ofReal_comp.inv hrC).const_mul (11 / 2 : ℂ)
  have hlin := ((hasDerivAt_id r).ofReal_comp.const_mul ((h : ℂ) * Complex.I)).div_const 4
  refine ((hinv.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [homogeneousSpectralLocalizationSlope, id_eq, Pi.add_apply, Pi.inv_apply]
    ring
  · dsimp only [homogeneousSpectralLocalizationSlopeDeriv, id_eq]
    push_cast
    field_simp [hrC]

theorem homogeneousSpectralLocalizationState_hasDerivAt
    (h r : ℝ) (hr : 0 < r) (U : ℝ → ℂ × ℂ) (K S : ℂ)
    (hU : HasDerivAt U ((U r).2,
      -2 * homogeneousSpectralLocalizationSlope h r * (U r).2 + K * (U r).1 + S) r) :
    HasDerivAt (homogeneousSpectralLocalizationState h U)
      ((homogeneousSpectralLocalizationState h U r).2,
        (K + homogeneousSpectralLocalizationSlopeDeriv h r +
          homogeneousSpectralLocalizationSlope h r ^ 2) *
            (homogeneousSpectralLocalizationState h U r).1 +
          homogeneousSpectralLocalizationFactor h r * S) r := by
  have hp := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hm := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_def] at hp hm
  have hA := homogeneousSpectralLocalizationFactor_hasDerivAt h r hr
  have hB := homogeneousSpectralLocalizationSlope_hasDerivAt h r hr
  refine ((hA.mul hp).prodMk (hA.mul (hm.add (hB.mul hp)))).congr_deriv (Eq.symm ?_)
  · apply Prod.ext <;> dsimp only [homogeneousSpectralLocalizationState,
      Function.comp_def, Pi.add_apply, Pi.mul_apply] <;> ring

theorem homogeneousSpectralLocalization_coefficient
    (h r a b eta : ℝ) (lam : ℂ) (hr : 0 < r) (hh : h^2 = 1) :
    (-(b : ℂ) - (h : ℂ) * Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) +
        homogeneousSpectralLocalizationSlopeDeriv h r + homogeneousSpectralLocalizationSlope h r ^ 2 =
      -(((r^2 / 16 + b - h * lam.im - (eta + 99 / 4) / r^2 : ℝ) : ℂ) +
        (h : ℂ) * Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
  have hlam : lam = (lam.re : ℂ) + Complex.I * (lam.im : ℂ) := by
    simpa only [mul_comm] using (Complex.re_add_im lam).symm
  conv_lhs => rw [hlam]
  dsimp only [homogeneousSpectralLocalizationSlope, homogeneousSpectralLocalizationSlopeDeriv]
  push_cast
  field_simp [hrC]
  ring_nf
  simp only [Complex.I_sq, hhC]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Liouville gauge preserves the uniform inverse-square coupling bound. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem homogeneousSpectralLocalization_phase_norm (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r /
      homogeneousSpectralLocalizationFactor (-h) r‖ = 1 := by
  rw [norm_div, homogeneousSpectralLocalizationFactor_norm h r hr,
    homogeneousSpectralLocalizationFactor_norm (-h) r hr,
    div_self (Real.rpow_pos_of_pos hr _).ne']

theorem homogeneousSpectralLocalization_coupling_bound
    (h r : ℝ) (hr : 0 < r) (D C u v : ℂ) :
    ‖D * u + C * (homogeneousSpectralLocalizationFactor h r /
      homogeneousSpectralLocalizationFactor (-h) r) * v‖ ≤
      (‖D‖ + ‖C‖) * max ‖u‖ ‖v‖ := by
  calc
    _ ≤ ‖D * u‖ + ‖C * (homogeneousSpectralLocalizationFactor h r /
        homogeneousSpectralLocalizationFactor (-h) r) * v‖ := norm_add_le _ _
    _ = ‖D‖ * ‖u‖ + ‖C‖ * ‖v‖ := by
      rw [norm_mul, norm_mul, norm_mul, homogeneousSpectralLocalization_phase_norm h r hr,
        mul_one]
    _ ≤ ‖D‖ * max ‖u‖ ‖v‖ + ‖C‖ * max ‖u‖ ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    _ = _ := by ring

theorem homogeneousSpectralLocalization_uniform_potential (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, innerBoundaryRadius < r →
      r^2 * (‖spectralDiagonalCoefficient (n + radialInnerShootingThreshold)
        (radialMatchedProfile n z r)‖ +
        ‖spectralCrossCoefficient (n + radialInnerShootingThreshold)
          (radialMatchedProfile n z r)‖) < ε := by
  filter_upwards [radialMatched_exterior_pressure_small (ε / 2) (by positivity)] with n hn z r hr
  let m := n + radialInnerShootingThreshold
  let a := radialShootingA n
  let P := ‖radialMatchedProfile n z r‖^(2*m)
  have ha : 0 < a := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 : a < 1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  have hma : 2 * a * (m : ℝ) = 1 := radialShootingA_power n (profileMatchingParameter z)
  have hm : 1 ≤ m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hcoef : (2 * (m : ℝ) + 1) * a ≤ 2 := by nlinarith
  have hnonneg : 0 ≤ r^2 * (P / a) := by positivity
  have he : r^2 * ((2 * (m : ℝ) + 1) * P) =
      ((2 * (m : ℝ) + 1) * a) * (r^2 * (P / a)) := by
    field_simp [ha.ne']
  rw [spectralCoefficient_norm_sum _ hm]
  change r^2 * ((2 * (m : ℝ) + 1) * P) < ε
  rw [he]
  have hb : r^2 * (P / a) < ε / 2 := hn z r hr
  exact (mul_le_mul_of_nonneg_right hcoef hnonneg).trans_lt (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact two-channel Schrodinger equations after the radial Liouville transform. -/

namespace DefocusingNLS

private theorem localization_source (A B D C f g : ℂ) (hB : B ≠ 0) :
    A * (D * f + C * g) = D * (A * f) + C * (A / B) * (B * g) := by
  field_simp [hB]

theorem homogeneousSpectralLocalization_eigenpair
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    let P := homogeneousSpectralLocalizationState 1 (fun t => (f t, deriv f t))
    let M := homogeneousSpectralLocalizationState (-1) (fun t => (g t, deriv g t))
    let D := spectralDiagonalCoefficient m (Q r)
    let C := spectralCrossCoefficient m (Q r)
    HasDerivAt P ((P r).2,
      -((homogeneousSpectralLocalizationFrequency 1 b eta lam.im r : ℂ) +
        Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) * (P r).1 +
      D * (P r).1 + C * (homogeneousSpectralLocalizationFactor 1 r /
        homogeneousSpectralLocalizationFactor (-1) r) * (M r).1) r ∧
    HasDerivAt M ((M r).2,
      -((homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r : ℂ) -
        Complex.I * ((a + lam.re - 3 : ℝ) : ℂ)) * (M r).1 +
      star D * (M r).1 + star C * (homogeneousSpectralLocalizationFactor (-1) r /
        homogeneousSpectralLocalizationFactor 1 r) * (P r).1) r := by
  intro P M D C
  have hd := harmonicRadialState_hasDerivAt a b m Q f g (eta : ℂ) lam hf hg he r hr
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hd
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hd
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hp hm
  have hplus : HasDerivAt (fun t => (f t, deriv f t))
      (deriv f r, -2 * homogeneousSpectralLocalizationSlope 1 r * deriv f r +
        (-(b : ℂ) - Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) * f r +
        (D * f r + C * g r)) r := by
    change HasDerivAt (fun t => (f t, deriv f t)) _ r at hp
    apply hp.congr_deriv
    apply Prod.ext
    · rfl
    · dsimp only [spectralPhysicalCircularField, harmonicRadialState,
        homogeneousSpectralLocalizationSlope, D, C]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hminus : HasDerivAt (fun t => (g t, deriv g t))
      (deriv g r, -2 * homogeneousSpectralLocalizationSlope (-1) r * deriv g r +
        (-(b : ℂ) + Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2) * g r +
        (star D * g r + star C * f r)) r := by
    change HasDerivAt (fun t => (g t, deriv g t)) _ r at hm
    apply hm.congr_deriv
    apply Prod.ext
    · rfl
    · dsimp only [spectralPhysicalCircularField, harmonicRadialState,
        homogeneousSpectralLocalizationSlope, D, C]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hP := homogeneousSpectralLocalizationState_hasDerivAt 1 r hr _
    (-(b : ℂ) - Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2)
    (D * f r + C * g r) hplus
  have hM := homogeneousSpectralLocalizationState_hasDerivAt (-1) r hr _
    (-(b : ℂ) + Complex.I * ((a : ℂ) + lam) + (eta : ℂ) / (r : ℂ)^2)
    (star D * g r + star C * f r) hminus
  have hAp : homogeneousSpectralLocalizationFactor 1 r ≠ 0 := Complex.exp_ne_zero _
  have hAm : homogeneousSpectralLocalizationFactor (-1) r ≠ 0 := Complex.exp_ne_zero _
  constructor
  · apply hP.congr_deriv
    apply Prod.ext
    · rfl
    · have hc := homogeneousSpectralLocalization_coefficient 1 r a b eta lam hr (by norm_num)
      norm_num at hc
      rw [hc]
      dsimp only [P, M, homogeneousSpectralLocalizationState, homogeneousSpectralLocalizationFrequency]
      rw [localization_source _ _ D C (f r) (g r) hAm]
      push_cast
      ring
  · apply hM.congr_deriv
    apply Prod.ext
    · rfl
    · have hc := homogeneousSpectralLocalization_coefficient (-1) r a b eta lam hr (by norm_num)
      norm_num at hc
      rw [hc]
      dsimp only [P, M, homogeneousSpectralLocalizationState, homogeneousSpectralLocalizationFrequency]
      rw [localization_source _ _ (star D) (star C) (g r) (f r) hAp]
      push_cast
      ring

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationRemote
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two remote leading eigenvectors have a uniform gap.  The scalar
`c` is the actual combination `h * omega / r² + ell * (ell + 10) / r⁴`. -/

namespace DefocusingNLS

theorem homogeneousSpectralLocalizationRemoteRoot_equation
    (h j c : ℝ) (hh : h^2 = 1) (hj : j^2 = 1) (hc : c ≤ 1 / 16) :
    homogeneousSpectralLocalizationRemoteRoot h j c ^ 2 +
        (h : ℂ) * Complex.I / 2 * homogeneousSpectralLocalizationRemoteRoot h j c -
        (c : ℂ) = 0 := by
  have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
  have hjC : (j : ℂ)^2 = 1 := by exact_mod_cast hj
  have hs : (Real.sqrt (1 / 16 - c) : ℂ)^2 = (1 / 16 : ℂ) - (c : ℂ) := by
    have he := congrArg Complex.ofReal (Real.sq_sqrt (sub_nonneg.mpr hc))
    push_cast at he
    exact he
  dsimp only [homogeneousSpectralLocalizationRemoteRoot]
  push_cast
  ring_nf
  simp only [Complex.I_sq, hhC, hjC, hs]
  ring

theorem homogeneousSpectralLocalizationRemoteField_eigenvector
    (h j c : ℝ) (hh : h^2 = 1) (hj : j^2 = 1) (hc : c ≤ 1 / 16) :
    homogeneousSpectralLocalizationRemoteField h c
      (1, homogeneousSpectralLocalizationRemoteRoot h j c) =
      homogeneousSpectralLocalizationRemoteRoot h j c •
        (1, homogeneousSpectralLocalizationRemoteRoot h j c) := by
  have he := homogeneousSpectralLocalizationRemoteRoot_equation h j c hh hj hc
  apply Prod.ext
  · simp only [homogeneousSpectralLocalizationRemoteField, Prod.smul_fst, smul_eq_mul, mul_one]
  · dsimp only [homogeneousSpectralLocalizationRemoteField, Prod.smul_snd, smul_eq_mul]
    linear_combination -he

theorem homogeneousSpectralLocalizationRemoteRoot_gap
    (h c : ℝ) (hh : h^2 = 1) :
    ‖homogeneousSpectralLocalizationRemoteRoot h 1 c -
      homogeneousSpectralLocalizationRemoteRoot h (-1) c‖ =
      2 * Real.sqrt (1 / 16 - c) := by
  have habs : |h| = 1 := by nlinarith [sq_abs h, abs_nonneg h]
  have he : homogeneousSpectralLocalizationRemoteRoot h 1 c -
      homogeneousSpectralLocalizationRemoteRoot h (-1) c =
      (2 : ℂ) * (h : ℂ) * Complex.I * (Real.sqrt (1 / 16 - c) : ℂ) := by
    dsimp only [homogeneousSpectralLocalizationRemoteRoot]
    push_cast
    ring
  rw [he, norm_mul, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    habs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one]

theorem homogeneousSpectralLocalizationRemoteRoot_uniform
    (h c : ℝ) (hh : h^2 = 1) (hc : |c| ≤ 1 / 32) :
    1 / 4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h 1 c -
      homogeneousSpectralLocalizationRemoteRoot h (-1) c‖ ∧
    homogeneousSpectralLocalizationRemoteRoot h 1 c ≠
      homogeneousSpectralLocalizationRemoteRoot h (-1) c := by
  have hcu : c ≤ 1 / 32 := (abs_le.mp hc).2
  have hd : 0 ≤ 1 / 16 - c := by linarith
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg (1 / 16 - c)
  have hgap := homogeneousSpectralLocalizationRemoteRoot_gap h c hh
  have hb : 1 / 4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h 1 c -
      homogeneousSpectralLocalizationRemoteRoot h (-1) c‖ := by
    rw [hgap]
    nlinarith
  refine ⟨hb, ?_⟩
  intro heq
  rw [heq, sub_self, norm_zero] at hb
  norm_num at hb

theorem homogeneousSpectralLocalizationRemoteRoot_norm
    (h j c : ℝ) (hh : h^2 = 1) (hj : j^2 = 1) (hc : |c| ≤ 1 / 32) :
    ‖homogeneousSpectralLocalizationRemoteRoot h j c‖ ≤ 1 := by
  have habs : |h| = 1 := by nlinarith [sq_abs h, abs_nonneg h]
  have jabs : |j| = 1 := by nlinarith [sq_abs j, abs_nonneg j]
  have hcl := (abs_le.mp hc).1
  have hcu := (abs_le.mp hc).2
  have hd : 0 ≤ 1 / 16 - c := by linarith
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg (1 / 16 - c)
  have hs1 : Real.sqrt (1 / 16 - c) ≤ 1 / 2 := by nlinarith
  have ha : |(-1 / 4 : ℝ) + j * Real.sqrt (1 / 16 - c)| ≤
      1 / 4 + Real.sqrt (1 / 16 - c) := by
    calc
      _ ≤ |(-1 / 4 : ℝ)| + |j * Real.sqrt (1 / 16 - c)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, jabs, abs_of_nonneg hs0]; norm_num
  simp only [homogeneousSpectralLocalizationRemoteRoot, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, habs, mul_one, one_mul]
  linarith

theorem homogeneousSpectralLocalizationRemoteFrame_bounds
    (h c : ℝ) (hh : h^2 = 1) (hc : |c| ≤ 1 / 32) :
    let u : ℂ × ℂ := (1, homogeneousSpectralLocalizationRemoteRoot h 1 c)
    let v : ℂ × ℂ := (1, homogeneousSpectralLocalizationRemoteRoot h (-1) c)
    spectralValueDet u v ≠ 0 ∧ ‖spectralTwoColumns u v‖ ≤ 2 ∧
      ‖spectralValueInverse u v‖ ≤ 8 := by
  intro u v
  have hp := homogeneousSpectralLocalizationRemoteRoot_norm h 1 c hh (by norm_num) hc
  have hm := homogeneousSpectralLocalizationRemoteRoot_norm h (-1) c hh (by norm_num) hc
  have hgap := (homogeneousSpectralLocalizationRemoteRoot_uniform h c hh hc).1
  have hdet : 1 / 4 ≤ ‖spectralValueDet u v‖ := by
    simpa only [spectralValueDet, u, v, one_mul, mul_one, norm_sub_rev] using hgap
  have hdet0 : 0 < ‖spectralValueDet u v‖ := by linarith
  have hu : ‖u‖ ≤ 1 := by simpa only [u, Prod.norm_def, norm_one, max_le_iff, le_refl, true_and] using hp
  have hv : ‖v‖ ≤ 1 := by simpa only [v, Prod.norm_def, norm_one, max_le_iff, le_refl, true_and] using hm
  have hcol := homogeneousTwoColumns_norm u v
  refine ⟨norm_pos_iff.mp hdet0, by linarith, ?_⟩
  have hfirst : ‖(v.2, -u.2)‖ ≤ 1 := by
    simpa only [u, v, Prod.norm_def, norm_neg, max_le_iff] using And.intro hm hp
  have hsecond : ‖(-v.1, u.1)‖ ≤ 1 := by simp only [u, v, Prod.norm_def, norm_neg, norm_one, max_self, le_refl]
  have hc2 : ‖spectralTwoColumns (v.2, -u.2) (-v.1, u.1)‖ ≤ 2 :=
    (homogeneousTwoColumns_norm _ _).trans (by linarith)
  have hinv : ‖spectralValueDet u v‖⁻¹ ≤ 4 :=
    (inv_le_iff_one_le_mul₀ hdet0).mpr (by linarith)
  rw [spectralValueInverse, norm_smul, norm_inv]
  exact (mul_le_mul hinv hc2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationSubunit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform finite-order bounds for the polynomial nonlinearity on strictly
subunit balls.  Complexifying the two real variables permits Cauchy estimates
with constants independent of the power. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem homogeneousSubunitPolynomial_contDiff (n : ℕ) :
    ContDiff ℂ ∞ (homogeneousSubunitPolynomial n) := by
  exact (contDiff_fst.pow (n + 1)).mul (contDiff_snd.pow n)

theorem homogeneousSubunitPolynomial_norm (n : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (x : ℂ × ℂ) (hx : ‖x‖ ≤ ρ) :
    ‖homogeneousSubunitPolynomial n x‖ ≤ ρ ^ (2 * n + 1) := by
  have hx₁ : ‖x.1‖ ≤ ρ := (norm_fst_le x).trans hx
  have hx₂ : ‖x.2‖ ≤ ρ := (norm_snd_le x).trans hx
  calc
    _ = ‖x.1‖ ^ (n + 1) * ‖x.2‖ ^ n := by
      simp only [homogeneousSubunitPolynomial, norm_mul, norm_pow]
    _ ≤ ρ ^ (n + 1) * ρ ^ n := by gcongr
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The gap between the two radii absorbs every fixed derivative order. -/
theorem homogeneousSubunitPolynomial_derivatives (k : ℕ) (ρ σ : ℝ)
    (hρ : 0 ≤ ρ) (hρσ : ρ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : ℂ × ℂ, ‖x‖ ≤ ρ →
      ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x‖ ≤
        C * σ ^ (2 * n + 1) := by
  induction k generalizing ρ with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro n x hx
    rw [norm_iteratedFDeriv_zero, one_mul]
    exact homogeneousSubunitPolynomial_norm n σ (hρ.trans hρσ.le) x
      (hx.trans hρσ.le)
  | succ k ih =>
    let τ : ℝ := (ρ + σ) / 2
    have hρτ : ρ < τ := by dsimp only [τ] <;> linarith
    have hτσ : τ < σ := by dsimp only [τ] <;> linarith
    obtain ⟨B, hB, hjet⟩ := ih τ (hρ.trans hρτ.le) hτσ
    let δ : ℝ := τ - ρ
    have hδ : 0 < δ := sub_pos.mpr hρτ
    refine ⟨2 * B / δ, by positivity, ?_⟩
    intro n x hx
    have hxτ : ‖x‖ ≤ τ := hx.trans hρτ.le
    have hd : Differentiable ℂ (iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n)) :=
      ContDiff.differentiable_iteratedFDeriv (n := ∞) (by exact_mod_cast ENat.natCast_lt_top k)
        (homogeneousSubunitPolynomial_contDiff n)
    have hmaps : MapsTo (iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n))
        (Metric.ball x δ)
        (Metric.closedBall (iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x)
          (2 * (B * σ ^ (2 * n + 1)))) := by
      intro y hy
      have hxy : ‖y - x‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hyτ : ‖y‖ ≤ τ := by
        have hn := norm_add_le (y - x) x
        rw [sub_add_cancel] at hn
        dsimp only [δ] at hxy
        linarith
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        _ ≤ ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) y‖ +
            ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x‖ := norm_sub_le _ _
        _ ≤ B * σ ^ (2 * n + 1) + B * σ ^ (2 * n + 1) :=
          add_le_add (hjet n y hyτ) (hjet n x hxτ)
        _ = _ := by ring
    have hb := Complex.norm_fderiv_le_div_of_mapsTo_ball hd.differentiableOn hmaps hδ
    calc
      _ = ‖fderiv ℂ (iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n)) x‖ :=
        norm_fderiv_iteratedFDeriv.symm
      _ ≤ 2 * (B * σ ^ (2 * n + 1)) / δ := hb
      _ = _ := by ring

/-- All fixed-order complexified jets tend uniformly to zero on a subunit ball. -/
theorem homogeneousSubunitPolynomial_derivatives_small (k : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℂ × ℂ, ‖x‖ ≤ ρ →
      ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x‖ < ε := by
  let σ : ℝ := (ρ + 1) / 2
  have hρσ : ρ < σ := by dsimp only [σ] <;> linarith
  have hσ : 0 ≤ σ := hρ.trans hρσ.le
  have hσ1 : σ < 1 := by dsimp only [σ] <;> linarith
  obtain ⟨C, hC, hjet⟩ := homogeneousSubunitPolynomial_derivatives k ρ σ hρ hρσ
  have ht : Tendsto (fun n : ℕ => C * σ ^ (2 * n + 1)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg σ)
      (pow_lt_one₀ hσ hσ1 (by decide : 2 ≠ 0))
    convert hp.mul_const (C * σ) using 1
    · funext n
      rw [pow_succ, pow_mul]
      ring
    · ring_nf
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  exact (hjet n x hx).trans_lt hn

theorem homogeneousSubunitPolynomial_real_norm (n k : ℕ) (x : ℂ × ℂ) :
    ‖iteratedFDeriv ℝ k (homogeneousSubunitPolynomial n) x‖ =
      ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x‖ := by
  have hc : ContDiffAt ℂ k (homogeneousSubunitPolynomial n) x :=
    (homogeneousSubunitPolynomial_contDiff n).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he := hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  change (iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) x).restrictScalars ℝ =
    iteratedFDeriv ℝ k (homogeneousSubunitPolynomial n) x at he
  rw [← he, ContinuousMultilinearMap.norm_restrictScalars]

theorem homogeneousSubunitPolynomial_oddPower_bound (n k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (oddPowerNonlinearity n) z‖ ≤
      ‖iteratedFDeriv ℂ k (homogeneousSubunitPolynomial n) (z, star z)‖ := by
  have he : oddPowerNonlinearity n =
      homogeneousSubunitPolynomial n ∘ homogeneousSubunitDiagonal.toContinuousLinearMap := rfl
  rw [he, homogeneousSubunitDiagonal.toContinuousLinearMap.iteratedFDeriv_comp_right
    ((homogeneousSubunitPolynomial_contDiff n).restrict_scalars ℝ) z (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)]
  exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _
    (fun _ => homogeneousSubunitDiagonal)).trans_eq
      (homogeneousSubunitPolynomial_real_norm n k (z, star z))

/-- Uniform decay holds for the actual real odd-power derivatives, including
the real-linear derivative used in the spectral potential. -/
theorem homogeneous_oddPower_derivatives_subunit (k : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖iteratedFDeriv ℝ k (oddPowerNonlinearity n) z‖ < ε := by
  filter_upwards [homogeneousSubunitPolynomial_derivatives_small k ρ hρ hρ1 ε hε]
    with n hn
  intro z hz
  apply (homogeneousSubunitPolynomial_oddPower_bound n k z).trans_lt
  apply hn (z, star z)
  simpa only [Prod.norm_def, norm_star, max_self] using hz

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGreenBranchBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Convert the piecewise Green bound to both closed integration intervals.
At the diagonal the derivative jump contributes exactly one inverse weight. -/

open Set
namespace DefocusingNLS

theorem spectralGreen_diagonal_jump (D U : ℂ × ℂ) (W : ℂ) (hW : W ≠ 0)
    (hdet : spectralScalarWronskian D U = W) :
    (D.1/W) • U = (U.1/W) • D+(0,1) := by
  apply Prod.ext
  · change D.1/W*U.1 = U.1/W*D.1+0
    ring
  · change D.1/W*U.2 = U.1/W*D.2+1
    dsimp only [spectralScalarWronskian] at hdet
    field_simp
    linear_combination hdet

theorem spectralGreen_closed_branch_bounds
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (k : ℝ → ℝ) (R E A kap r : ℝ)
    (hr : r ∈ Icc R E) (hA : 0 ≤ A) (hkap : 0 < kap)
    (hk : ∀ t ∈ Icc R E, kap ≤ k t) (hW : W ≠ 0)
    (hdet : spectralScalarWronskian (D r) (U r) = W)
    (hgreen : ∀ t ∈ Icc R E,
      spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A/(k t)) :
    (∀ t ∈ Icc R r, spectralShellNorm (k r) (((D t).1/W) • U r) ≤ (A+1)/kap) ∧
      (∀ t ∈ Icc r E, spectralShellNorm (k r) (((U t).1/W) • D r) ≤ (A+1)/kap) := by
  have hkr : 0 < k r := hkap.trans_le (hk r hr)
  have hconst : A/kap ≤ (A+1)/kap := by gcongr; linarith
  constructor
  · intro t ht
    have htE : t ∈ Icc R E := ⟨ht.1,ht.2.trans hr.2⟩
    by_cases htr : t = r
    · subst t
      rw [spectralGreen_diagonal_jump (D r) (U r) W hW hdet]
      have hb := hgreen r hr
      rw [spectralScalarGreenState,ite_eq_left le_rfl] at hb
      calc
        _ ≤ spectralShellNorm (k r) (((U r).1/W) • D r)+spectralShellNorm (k r) (0,1) :=
          spectralShellNorm_add_le _ hkr.le _ _
        _ ≤ A/(k r)+(k r)⁻¹ := by
          simpa only [spectralShellNorm,norm_zero,mul_zero,norm_one,inv_mul_cancel₀,
            mul_one,zero_add] using add_le_add hb (le_refl ((k r)⁻¹))
        _ = (A+1)/(k r) := by ring
        _ ≤ (A+1)/kap := div_le_div_of_nonneg_left (by linarith) hkap (hk r hr)
    · have hrt : ¬r ≤ t := not_le.mpr (lt_of_le_of_ne ht.2 htr)
      have hb := hgreen t htE
      rw [spectralScalarGreenState,ite_eq_right hrt] at hb
      exact hb.trans ((div_le_div_of_nonneg_left hA hkap (hk t htE)).trans hconst)
  · intro t ht
    have htE : t ∈ Icc R E := ⟨hr.1.trans ht.1,ht.2⟩
    have hb := hgreen t htE
    rw [spectralScalarGreenState,ite_eq_left ht.1] at hb
    exact hb.trans ((div_le_div_of_nonneg_left hA hkap (hk t htE)).trans hconst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCouplingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel perturbation has small Green norm when the scalar shell
frequencies are large. The coefficient decay is exactly the exterior r⁻² decay. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellPairNorm_nonneg (kp km : ℝ) (hkp : 0≤ kp)
    (u : (ℂ × ℂ) × (ℂ × ℂ)) : 0≤ spectralShellPairNorm kp km u :=
  (spectralShellNorm_nonneg kp hkp u.1).trans (le_max_left _ _)

theorem spectralShellPairNorm_values (kp km k : ℝ) (hk : 0<k)
    (hkp : k≤ kp) (hkm : k≤ km) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    ‖u.1.1‖≤ spectralShellPairNorm kp km u/k ∧
      ‖u.2.1‖≤ spectralShellPairNorm kp km u/k := by
  have hp := (spectralShellNorm_value kp (hk.trans_le hkp) u.1)
  have hm := (spectralShellNorm_value km (hk.trans_le hkm) u.2)
  constructor
  · apply hp.trans
    exact div_le_div₀ (spectralShellPairNorm_nonneg kp km (hk.trans_le hkp).le u)
      (le_max_left _ _) hk hkp
  · apply hm.trans
    exact div_le_div₀ (spectralShellPairNorm_nonneg kp km (hk.trans_le hkp).le u)
      (le_max_right _ _) hk hkm

theorem spectral_inverse_square_integral (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)=R⁻¹-E⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc R E) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (hR.trans_le ht.1))
  have hi : IntervalIntegrable (fun t : ℝ => -(t^2)⁻¹) volume R E := by
    apply ContinuousOn.intervalIntegrable_of_Icc hRE
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (hR.trans_le ht.1))) |>.neg
  have hd (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    convert! (hasDerivAt_id t).inv (ne_of_gt (hR.trans ht.1)) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq,neg_div,one_div]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRE hc hd hi
  rw [intervalIntegral.integral_neg] at he
  linarith

theorem spectral_inverse_square_integral_le (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)≤ R⁻¹ := by
  rw [spectral_inverse_square_integral R E hR hRE]
  exact sub_le_self _ (inv_nonneg.mpr (hR.trans_le hRE).le)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGreenIntegralBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An operator bound for the actual Green integral from its two scalar action bounds. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarGreenIntegral_shell_bound
    (R E r k : ℝ) (hr : r ∈ Icc R E) (hk : 0≤ k)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ) (B : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R E)) (hU : ContinuousOn U (Icc R E))
    (hf : ContinuousOn f (Icc R E)) (hB : ContinuousOn B (Icc R E))
    (hleft : ∀ t ∈ Icc R r,
      spectralShellNorm k (((D t).1/W) • U r)≤ B t)
    (hright : ∀ t ∈ Icc r E,
      spectralShellNorm k (((U t).1/W) • D r)≤ B t) :
    spectralShellNorm k (spectralScalarGreenIntegral R E D U W f r)≤
      ∫ t in R..E, B t*‖f t‖ := by
  let FL := fun t => f t • (((D t).1/W) • U r)
  let FR := fun t => f t • (((U t).1/W) • D r)
  have hFL : ContinuousOn FL (Icc R E) := by dsimp only [FL]; fun_prop
  have hFR : ContinuousOn FR (Icc R E) := by dsimp only [FR]; fun_prop
  have hBL (t : ℝ) (ht : t ∈ Icc R r) : spectralShellNorm k (FL t)≤ B t*‖f t‖ := by
    dsimp only [FL]
    rw [spectralShellNorm_smul]
    exact (mul_le_mul_of_nonneg_left (hleft t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hBR (t : ℝ) (ht : t ∈ Icc r E) : spectralShellNorm k (FR t)≤ B t*‖f t‖ := by
    dsimp only [FR]
    rw [spectralShellNorm_smul]
    exact (mul_le_mul_of_nonneg_left (hright t ht) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have heL : (∫ t in R..r, (D t).1*f t/W) • U r=∫ t in R..r, FL t := by
    rw [← intervalIntegral.integral_smul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [FL]
    rw [smul_smul]
    congr 1
    ring
  have heR : (∫ t in r..E, (U t).1*f t/W) • D r=∫ t in r..E, FR t := by
    rw [← intervalIntegral.integral_smul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [FR]
    rw [smul_smul]
    congr 1
    ring
  have hbc : ContinuousOn (fun t => B t*‖f t‖) (Icc R E) := hB.mul hf.norm
  have hsubL : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hsubR : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  calc
    _ = spectralShellNorm k ((∫ t in R..r, FL t)+(∫ t in r..E, FR t)) := by
      rw [spectralScalarGreenIntegral,heL,heR]
    _ ≤ spectralShellNorm k (∫ t in R..r, FL t)+spectralShellNorm k (∫ t in r..E, FR t) :=
      spectralShellNorm_add_le k hk _ _
    _ ≤ (∫ t in R..r, B t*‖f t‖)+(∫ t in r..E, B t*‖f t‖) :=
      add_le_add
        (spectralShellNorm_integral_bound R r k hr.1 hk FL _ (hFL.mono hsubL) (hbc.mono hsubL) hBL)
        (spectralShellNorm_integral_bound r E k hr.2 hk FR _ (hFR.mono hsubR) (hbc.mono hsubR) hBR)
    _ = _ := intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable_of_Icc hr.1 (hbc.mono hsubL))
      (ContinuousOn.intervalIntegrable_of_Icc hr.2 (hbc.mono hsubR))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGreenSmallness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Green correction is small by the precise factor 1/(R kappa²),
where kappa is the lower bound for the square-root frequency weight. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarGreenIntegral_small
    (R E r k kap A C M : ℝ) (hR : 0<R) (hr : r ∈ Icc R E)
    (hk : 0≤ k) (hkap : 0<kap) (hA : 0≤ A) (hC : 0≤ C) (hM : 0≤ M)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc R E)) (hU : ContinuousOn U (Icc R E))
    (hf : ContinuousOn f (Icc R E))
    (hleft : ∀ t ∈ Icc R r, spectralShellNorm k (((D t).1/W) • U r)≤ A/kap)
    (hright : ∀ t ∈ Icc r E, spectralShellNorm k (((U t).1/W) • D r)≤ A/kap)
    (hforcing : ∀ t ∈ Icc R E, ‖f t‖≤ C/(kap*t^2)*M) :
    spectralShellNorm k (spectralScalarGreenIntegral R E D U W f r)≤
      A*C*M/(kap^2*R) := by
  have hRE : R≤ E := hr.1.trans hr.2
  have hb := spectralScalarGreenIntegral_shell_bound R E r k hr hk D U W f
    (fun _ => A/kap) hD hU hf continuousOn_const hleft hright
  let B := A*C*M/kap^2
  have hB : 0≤ B := by dsimp only [B] <;> positivity
  have hi : ContinuousOn (fun t : ℝ => B*(t^2)⁻¹) (Icc R E) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      (fun t ht => pow_ne_zero _ (ne_of_gt (hR.trans_le ht.1))))
  have hm : (∫ t in R..E, A/kap*‖f t‖)≤∫ t in R..E, B*(t^2)⁻¹ := by
    apply intervalIntegral.integral_mono_on hRE
      (ContinuousOn.intervalIntegrable_of_Icc hRE (continuousOn_const.mul hf.norm))
      (ContinuousOn.intervalIntegrable_of_Icc hRE hi)
    intro t ht
    calc
      _ ≤ A/kap*(C/(kap*t^2)*M) :=
        mul_le_mul_of_nonneg_left (hforcing t ht) (div_nonneg hA hkap.le)
      _ = _ := by dsimp only [B] <;> ring
  calc
    _ ≤ ∫ t in R..E, B*(t^2)⁻¹ := hb.trans hm
    _ = B*(∫ t in R..E, (t^2)⁻¹) := intervalIntegral.integral_const_mul _ _
    _ ≤ B*R⁻¹ := mul_le_mul_of_nonneg_left (spectral_inverse_square_integral_le R E hR hRE) hB
    _ = _ := by dsimp only [B] <;> ring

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

theorem spectralScalarGreen_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W≠0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Icc R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Icc R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Icc R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r=(spectralScalarWronskian (q E) (U E)/W) • D r +
      (spectralScalarWronskian (D R) (q R)/W) • U r +
      spectralScalarGreenIntegral R E D U W f r := by
  let A := fun t => spectralScalarWronskian (D t) (q t)/W
  let B := fun t => spectralScalarWronskian (q t) (U t)/W
  have hAc : ContinuousOn A (Icc R E) := by dsimp only [A,spectralScalarWronskian]; fun_prop
  have hBc : ContinuousOn B (Icc R E) := by dsimp only [B,spectralScalarWronskian]; fun_prop
  have hAD : ∀ t ∈ Icc R E, HasDerivAt A ((D t).1*f t/W) t := by
    intro t ht
    have hd : HasDerivAt D (spectralScalarField (V t) (D t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hD t ht
    simpa only [zero_mul,sub_zero] using
      (spectralScalarWronskian_forced D q (V t) 0 (f t) t hd (hq t ht)).div_const W
  have hBD : ∀ t ∈ Icc R E, HasDerivAt B (-((U t).1*f t/W)) t := by
    intro t ht
    have hu : HasDerivAt U (spectralScalarField (V t) (U t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hU t ht
    have hh := (spectralScalarWronskian_forced q U (V t) (f t) 0 t (hq t ht) hu).div_const W
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hsubL : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hsubR : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hAc.mono hsubL)
    (fun t ht => hAD t ⟨ht.1.le,ht.2.le.trans hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 (((hDc.fst.mul hfc).div_const W).mono hsubL))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (hBc.mono hsubR)
    (fun t ht => hBD t ⟨hr.1.trans ht.1.le,ht.2.le⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.2 ((((hUc.fst.mul hfc).div_const W).neg).mono hsubR))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r=A R+∫ t in R..r, (D t).1*f t/W := by linear_combination -hiA
  have hb : B r=B E+∫ t in r..E, (U t).1*f t/W := by linear_combination hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r+A r • U r=q r at he
  rw [ha,hb] at he
  rw [← he]
  dsimp only [A,B,spectralScalarGreenIntegral]
  module

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreenBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The forced scalar solution separates into its prescribed left value,
the outgoing right error, and the Dirichlet Green correction. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalar_left_coefficient (D U q : ℂ × ℂ) (W : ℂ)
    (hD : D.1=0) (hU : U.1≠0) (hW : W≠0)
    (hdet : spectralScalarWronskian D U=W) :
    spectralScalarWronskian D q/W=q.1/U.1 := by
  have he : -D.2*U.1=W := by simpa only [spectralScalarWronskian,hD,zero_mul,zero_sub,neg_mul] using hdet
  dsimp only [spectralScalarWronskian]
  rw [hD,zero_mul,zero_sub]
  apply (div_eq_div_iff hW hU).mpr
  linear_combination q.1*he

theorem spectralScalar_right_coefficient (q U : ℂ × ℂ) (beta W : ℂ)
    (hU : U.2=beta*U.1) :
    spectralScalarWronskian q U/W=(-U.1/W)*(q.2-beta*q.1) := by
  dsimp only [spectralScalarWronskian]
  rw [hU]
  ring

theorem spectralScalarGreen_boundary_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W beta : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W≠0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Icc R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Icc R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Icc R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (hDR : (D R).1=0) (hUR : (U R).1≠0) (hUE : (U E).2=beta*(U E).1)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r=((q R).1/(U R).1) • U r+
      ((-((U E).1)/W)*((q E).2-beta*(q E).1)) • D r+
      spectralScalarGreenIntegral R E D U W f r := by
  have he := spectralScalarGreen_representation R E D U q V f W hDc hUc hqc hfc
    hW hdet hD hU hq r hr
  rw [spectralScalar_left_coefficient (D R) (U R) (q R) W hDR hUR hW
    (hdet R ⟨le_rfl,hr.1.trans hr.2⟩),
    spectralScalar_right_coefficient (q E) (U E) beta W hUE] at he
  simpa only [add_comm] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarRobinError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar boundary representation gives an explicit error estimate
relative to the outgoing extension of the prescribed left value. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_outgoing_extension_error
    (R E r k kap A C M B : ℝ) (hR : 0 < R) (hr : r ∈ Icc R E)
    (hk : 0 ≤ k) (hkap : 0 < kap) (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W beta : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Icc R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Icc R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Icc R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (hDR : (D R).1 = 0) (hUR : (U R).1 ≠ 0) (hUE : (U E).2 = beta*(U E).1)
    (hleft : ∀ t ∈ Icc R r, spectralShellNorm k (((D t).1/W) • U r) ≤ A/kap)
    (hright : ∀ t ∈ Icc r E, spectralShellNorm k (((U t).1/W) • D r) ≤ A/kap)
    (hforcing : ∀ t ∈ Icc R E, ‖f t‖ ≤ C/(kap*t^2)*M)
    (hboundary : ‖(q E).2-beta*(q E).1‖ ≤ B) :
    spectralShellNorm k (q r-((q R).1/(U R).1) • U r) ≤
      A/kap*B+A*C*M/(kap^2*R) := by
  let e := (q E).2-beta*(q E).1
  have he := spectralScalarGreen_boundary_representation R E D U q V f W beta
    hDc hUc hqc hfc hW hdet hD hU hq hDR hUR hUE r hr
  have hrep : q r-((q R).1/(U R).1) • U r =
      e • (((-((U E).1))/W) • D r)+spectralScalarGreenIntegral R E D U W f r := by
    rw [he,smul_smul]
    dsimp only [e]
    rw [mul_comm e]
    abel
  have hrightE := hright E ⟨hr.2,le_rfl⟩
  have hneg : spectralShellNorm k (((-((U E).1))/W) • D r) ≤ A/kap := by
    rw [neg_div,spectralShellNorm_smul,norm_neg]
    simpa only [spectralShellNorm_smul] using hrightE
  have hb : spectralShellNorm k (e • (((-((U E).1))/W) • D r)) ≤ A/kap*B := by
    rw [spectralShellNorm_smul]
    calc
      _ ≤ ‖e‖*(A/kap) := mul_le_mul_of_nonneg_left hneg (norm_nonneg _)
      _ ≤ B*(A/kap) := mul_le_mul_of_nonneg_right hboundary (div_nonneg hA hkap.le)
      _ = _ := mul_comm _ _
  have hg := spectralScalarGreenIntegral_small R E r k kap A C M hR hr hk hkap hA hC hM
    D U W f hDc hUc hfc hleft hright hforcing
  rw [hrep]
  exact (spectralShellNorm_add_le k hk _ _).trans (add_le_add hb hg)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFullBoundaryError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full Green bound controls both the coupled forcing and a remote
Robin derivative error relative to the prescribed inner value. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_full_boundary_error
    (R E r kap A C B M : ℝ) (hR : 0 < R) (hr : r ∈ Icc R E)
    (hkap : 0 < kap) (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (k : ℝ → ℝ) (hk : ∀ t ∈ Icc R E, kap ≤ k t)
    (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W beta : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Icc R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Icc R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Icc R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (hDR : (D R).1 = 0) (hUR : (U R).1 ≠ 0) (hUE : (U E).2 = beta*(U E).1)
    (hgreen : ∀ t ∈ Icc R E, spectralShellNorm (k r) (spectralScalarGreenState D U W r t) ≤ A/(k t))
    (hforcing : ∀ t ∈ Icc R E, ‖f t‖ ≤ C/(kap*t^2)*M)
    (hboundary : ‖(q E).2-beta*(q E).1‖ ≤ B/kap*M) :
    spectralShellNorm (k r) (q r-((q R).1/(U R).1) • U r) ≤
      ((A+1)*(B+C/R)/kap^2)*M := by
  obtain ⟨hl,hrt⟩ := spectralGreen_closed_branch_bounds D U W k R E A kap r
    hr hA hkap hk hW (hdet r hr) hgreen
  have hb := spectralScalar_outgoing_extension_error R E r (k r) kap (A+1) C M (B/kap*M)
    hR hr (hkap.trans_le (hk r hr)).le hkap (by linarith) hC hM D U q V f W beta
    hDc hUc hqc hfc hW hdet hD hU hq hDR hUR hUE hl hrt hforcing hboundary
  apply hb.trans_eq
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A compact-shell maximum makes the small Green and Robin corrections absorbable.
No a priori bound on the size of a particular solution is required. -/

open Set
namespace DefocusingNLS

theorem spectralShellPairNorm_add_le (kp km : ℝ) (hp : 0≤ kp) (hm : 0≤ km)
    (u v : (ℂ × ℂ) × (ℂ × ℂ)) :
    spectralShellPairNorm kp km (u+v)≤ spectralShellPairNorm kp km u+spectralShellPairNorm kp km v := by
  apply max_le
  · exact (spectralShellNorm_add_le kp hp u.1 v.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (spectralShellNorm_add_le km hm u.2 v.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem spectralShellPairNorm_continuousOn (R E : ℝ) (kp km : ℝ → ℝ)
    (u : ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hkp : ContinuousOn kp (Icc R E)) (hkm : ContinuousOn km (Icc R E))
    (hp : ∀ r ∈ Icc R E, kp r≠0) (hm : ∀ r ∈ Icc R E, km r≠0)
    (hu : ContinuousOn u (Icc R E)) :
    ContinuousOn (fun r => spectralShellPairNorm (kp r) (km r) (u r)) (Icc R E) := by
  exact ((hkp.mul hu.fst.fst.norm).add ((hkp.inv₀ hp).mul hu.fst.snd.norm)).sup
    ((hkm.mul hu.snd.fst.norm).add ((hkm.inv₀ hm).mul hu.snd.snd.norm))

theorem spectralShellPairNorm_exists_max (R E : ℝ) (hRE : R≤ E)
    (kp km : ℝ → ℝ) (u : ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hkp : ContinuousOn kp (Icc R E)) (hkm : ContinuousOn km (Icc R E))
    (hp : ∀ r ∈ Icc R E, 0<kp r) (hm : ∀ r ∈ Icc R E, 0<km r)
    (hu : ContinuousOn u (Icc R E)) :
    ∃ M : ℝ, 0≤ M ∧ (∀ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (u r)≤ M) ∧
      ∃ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (u r)=M := by
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hRE)
    (spectralShellPairNorm_continuousOn R E kp km u hkp hkm
      (fun r hr => (hp r hr).ne') (fun r hr => (hm r hr).ne') hu)
  exact ⟨_,spectralShellPairNorm_nonneg _ _ (hp r hr).le _,hmax,r,hr,rfl⟩

theorem spectralShellPairNorm_absorb (R E B theta : ℝ) (hRE : R≤ E)
    (htheta : 0≤ theta) (htheta1 : theta≤ 1/2)
    (kp km : ℝ → ℝ) (u v : ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hkp : ContinuousOn kp (Icc R E)) (hkm : ContinuousOn km (Icc R E))
    (hp : ∀ r ∈ Icc R E, 0<kp r) (hm : ∀ r ∈ Icc R E, 0<km r)
    (hu : ContinuousOn u (Icc R E))
    (hv : ∀ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (v r)≤ B)
    (herror : ∀ M : ℝ, 0≤ M → (∀ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (u r)≤ M) →
      ∀ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (u r-v r)≤ theta*M) :
    ∀ r ∈ Icc R E, spectralShellPairNorm (kp r) (km r) (u r)≤ 2*B ∧
      spectralShellPairNorm (kp r) (km r) (u r-v r)≤ 2*theta*B := by
  obtain ⟨M,hM,hbound,s,hs,heq⟩ := spectralShellPairNorm_exists_max R E hRE kp km u
    hkp hkm hp hm hu
  have herr := herror M hM hbound
  have hmax : M≤ theta*M+B := by
    calc
      M = spectralShellPairNorm (kp s) (km s) (u s) := heq.symm
      _ = spectralShellPairNorm (kp s) (km s) ((u s-v s)+v s) := by rw [sub_add_cancel]
      _ ≤ spectralShellPairNorm (kp s) (km s) (u s-v s)+
          spectralShellPairNorm (kp s) (km s) (v s) :=
        spectralShellPairNorm_add_le _ _ (hp s hs).le (hm s hs).le _ _
      _ ≤ theta*M+B := add_le_add (herr s hs) (hv s hs)
  have hMB : M≤ 2*B := by nlinarith
  intro r hr
  refine ⟨(hbound r hr).trans hMB, (herr r hr).trans ?_⟩
  calc
    theta*M≤ theta*(2*B) := mul_le_mul_of_nonneg_left hMB htheta
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledBoundarySystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar Green data, and the resulting two-channel outgoing boundary
estimate. The remote error is measured against the two endpoint values. -/

open Set
namespace DefocusingNLS

theorem SpectralScalarBoundarySystem.error_bound {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (kap C B M r : ℝ)
    (hR : 0 < R) (hr : r ∈ Icc R E) (hkap : 0 < kap) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hk : ∀ t ∈ Icc R E, kap ≤ S.k t)
    (q : ℝ → ℂ × ℂ) (f : ℝ → ℂ)
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hq : ∀ t ∈ Icc R E, HasDerivAt q (spectralScalarField (S.V t) (q t)+(0,f t)) t)
    (hforcing : ∀ t ∈ Icc R E, ‖f t‖ ≤ C/(kap*t^2)*M)
    (hboundary : ‖(q E).2-S.beta*(q E).1‖ ≤ B/kap*M) :
    spectralShellNorm (S.k r) (q r-S.extension (q R).1 r) ≤
      ((A+1)*(B+C/R)/kap^2)*M :=
  spectralScalar_full_boundary_error R E r kap A C B M hR hr hkap hA hC hM
    S.k hk S.D S.U q S.V f S.W S.beta S.continuous_D S.continuous_U hqc hfc
    S.wronskian_ne S.wronskian S.ode_D S.ode_U hq S.left_D S.left_U S.right_U
    (S.green r hr) hforcing hboundary

theorem spectralCoupled_boundary_error {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (kap C B M r : ℝ)
    (hR : 0 < R) (hr : r ∈ Icc R E) (hkap : 0 < kap)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hkp : ∀ t ∈ Icc R E, kap ≤ Sp.k t) (hkm : ∀ t ∈ Icc R E, kap ≤ Sm.k t)
    (q : ℝ → (ℂ × ℂ) × (ℂ × ℂ)) (fp fm : ℝ → ℂ)
    (hqc : ContinuousOn q (Icc R E))
    (hfp : ContinuousOn fp (Icc R E)) (hfm : ContinuousOn fm (Icc R E))
    (hqp : ∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).1)
      (spectralScalarField (Sp.V t) (q t).1+(0,fp t)) t)
    (hqm : ∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).2)
      (spectralScalarField (Sm.V t) (q t).2+(0,fm t)) t)
    (hforcingp : ∀ t ∈ Icc R E, ‖fp t‖ ≤ C/(kap*t^2)*M)
    (hforcingm : ∀ t ∈ Icc R E, ‖fm t‖ ≤ C/(kap*t^2)*M)
    (hbound : spectralShellPairNorm (Sp.k E) (Sm.k E) (q E) ≤ M)
    (hremote : max ‖(q E).1.2-Sp.beta*(q E).1.1‖ ‖(q E).2.2-Sm.beta*(q E).2.1‖ ≤
      B/E*max ‖(q E).1.1‖ ‖(q E).2.1‖) :
    spectralShellPairNorm (Sp.k r) (Sm.k r)
      (q r-(Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r)) ≤
      ((A+1)*(B/E+C/R)/kap^2)*M := by
  have hRE : R ≤ E := hr.1.trans hr.2
  have hE : 0 < E := hR.trans_le hRE
  have hvals := spectralShellPairNorm_values (Sp.k E) (Sm.k E) kap hkap
    (hkp E ⟨hRE,le_rfl⟩) (hkm E ⟨hRE,le_rfl⟩) (q E)
  have hv : max ‖(q E).1.1‖ ‖(q E).2.1‖ ≤ M/kap := max_le
    (hvals.1.trans (div_le_div_of_nonneg_right hbound hkap.le))
    (hvals.2.trans (div_le_div_of_nonneg_right hbound hkap.le))
  have hrem : max ‖(q E).1.2-Sp.beta*(q E).1.1‖ ‖(q E).2.2-Sm.beta*(q E).2.1‖ ≤
      (B/E)/kap*M := by
    calc
      _ ≤ B/E*max ‖(q E).1.1‖ ‖(q E).2.1‖ := hremote
      _ ≤ B/E*(M/kap) := mul_le_mul_of_nonneg_left hv (div_nonneg hB hE.le)
      _ = _ := by ring
  have hp := Sp.error_bound kap C (B/E) M r hR hr hkap hA hC hM hkp
    (fun t => (q t).1) fp hqc.fst hfp hqp hforcingp ((le_max_left _ _).trans hrem)
  have hm := Sm.error_bound kap C (B/E) M r hR hr hkap hA hC hM hkm
    (fun t => (q t).2) fm hqc.snd hfm hqm hforcingm ((le_max_right _ _).trans hrem)
  exact max_le hp hm

theorem spectralCoupled_boundary_absorb {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (kap C B L : ℝ)
    (hR : 0 < R) (hRE : R ≤ E) (hkap : 0 < kap)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hsmall : (A+1)*(B/E+C/R)/kap^2 ≤ 1/2)
    (hkp : ∀ t ∈ Icc R E, kap ≤ Sp.k t) (hkm : ∀ t ∈ Icc R E, kap ≤ Sm.k t)
    (q : ℝ → (ℂ × ℂ) × (ℂ × ℂ)) (fp fm : ℝ → ℂ)
    (hqc : ContinuousOn q (Icc R E))
    (hfp : ContinuousOn fp (Icc R E)) (hfm : ContinuousOn fm (Icc R E))
    (hqp : ∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).1)
      (spectralScalarField (Sp.V t) (q t).1+(0,fp t)) t)
    (hqm : ∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).2)
      (spectralScalarField (Sm.V t) (q t).2+(0,fm t)) t)
    (hforcingp : ∀ t ∈ Icc R E, ‖fp t‖ ≤ C/(kap*t^2)*spectralShellPairNorm (Sp.k t) (Sm.k t) (q t))
    (hforcingm : ∀ t ∈ Icc R E, ‖fm t‖ ≤ C/(kap*t^2)*spectralShellPairNorm (Sp.k t) (Sm.k t) (q t))
    (hremote : max ‖(q E).1.2-Sp.beta*(q E).1.1‖ ‖(q E).2.2-Sm.beta*(q E).2.1‖ ≤
      B/E*max ‖(q E).1.1‖ ‖(q E).2.1‖)
    (hext : ∀ r ∈ Icc R E, spectralShellPairNorm (Sp.k r) (Sm.k r)
      (Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r) ≤ L) :
    ∀ r ∈ Icc R E,
      spectralShellPairNorm (Sp.k r) (Sm.k r) (q r) ≤ 2*L ∧
      spectralShellPairNorm (Sp.k r) (Sm.k r)
        (q r-(Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r)) ≤
          2*((A+1)*(B/E+C/R)/kap^2)*L := by
  have hE : 0 < E := hR.trans_le hRE
  apply spectralShellPairNorm_absorb R E L ((A+1)*(B/E+C/R)/kap^2) hRE
    (by positivity) hsmall Sp.k Sm.k q
    (fun r => (Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r))
    Sp.continuous_k Sm.continuous_k Sp.positive_k Sm.positive_k hqc hext
  intro M hM hbound r hr
  exact spectralCoupled_boundary_error Sp Sm kap C B M r hR hr hkap hA hC hB hM hkp hkm q fp fm
    hqc hfp hfm hqp hqm
    (fun t ht => (hforcingp t ht).trans
      (mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)))
    (fun t ht => (hforcingm t ht).trans
      (mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)))
    (hbound E ⟨hRE,le_rfl⟩) hremote

theorem SpectralScalarBoundarySystem.inner_slope_bound {R E A : ℝ}
    (S : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E) (q : ℂ × ℂ) (eps : ℝ)
    (herror : spectralShellNorm (S.k R) (q-S.extension q.1 R) ≤ eps) :
    ‖q.2-((S.U R).2/(S.U R).1)*q.1‖ ≤ S.k R*eps := by
  have hk := S.positive_k R ⟨le_rfl,hRE⟩
  have hs := spectralShellNorm_slope (S.k R) hk (q-S.extension q.1 R)
  have he : (q-S.extension q.1 R).2 = q.2-((S.U R).2/(S.U R).1)*q.1 := by
    dsimp only [SpectralScalarBoundarySystem.extension,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
    ring
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left herror hk.le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellMatchedCoupling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The small coefficient in the shell Green argument is supplied by the
actual matched profile, uniformly in both spectral and angular parameters. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem spectralShellForcing_bound (m : ℕ) (Q : ℂ) (r kp km k C : ℝ)
    (hr : 0 < r) (hk : 0<k) (hkp : k≤ kp) (hkm : k≤ km)
    (u : (ℂ × ℂ) × (ℂ × ℂ))
    (hcoef : ‖spectralDiagonalCoefficient m Q‖+‖spectralCrossCoefficient m Q‖≤ C/r^2) :
    ‖spectralShellPlusForcing m Q r u‖≤ C/(k*r^2)*spectralShellPairNorm kp km u ∧
    ‖spectralShellMinusForcing m Q r u‖≤ C/(k*r^2)*spectralShellPairNorm kp km u := by
  obtain ⟨hp,hm⟩ := spectralShellPairNorm_values kp km k hk hkp hkm u
  have hN := spectralShellPairNorm_nonneg kp km (hk.trans_le hkp).le u
  have hcoef0 : 0 ≤ C/r^2 := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hcoef
  have hmax : max ‖u.1.1‖ ‖u.2.1‖≤ spectralShellPairNorm kp km u/k := max_le hp hm
  have hbound : (‖spectralDiagonalCoefficient m Q‖+‖spectralCrossCoefficient m Q‖)*
      max ‖u.1.1‖ ‖u.2.1‖≤ C/(k*r^2)*spectralShellPairNorm kp km u := by
    calc
      _ ≤ (C/r^2)*(spectralShellPairNorm kp km u/k) := by gcongr
      _ = _ := by ring
  constructor
  · exact (homogeneousSpectralLocalization_coupling_bound 1 r hr
      (spectralDiagonalCoefficient m Q) (spectralCrossCoefficient m Q) u.1.1 u.2.1).trans hbound
  · have hh := homogeneousSpectralLocalization_coupling_bound (-1) r hr
      (star (spectralDiagonalCoefficient m Q)) (star (spectralCrossCoefficient m Q)) u.2.1 u.1.1
    simpa only [spectralShellMinusForcing,norm_star,neg_neg,max_comm] using hh.trans (by simpa only [norm_star,max_comm] using hbound)

theorem radialMatched_shell_forcing_bound (C : ℝ) (hC : 0<C) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r kp km k : ℝ,
      innerBoundaryRadius < r → 0<k → k≤ kp → k≤ km →
      ∀ u : (ℂ × ℂ) × (ℂ × ℂ),
      ‖spectralShellPlusForcing (n+radialInnerShootingThreshold)
        (radialMatchedProfile n z r) r u‖≤ C/(k*r^2)*spectralShellPairNorm kp km u ∧
      ‖spectralShellMinusForcing (n+radialInnerShootingThreshold)
        (radialMatchedProfile n z r) r u‖≤ C/(k*r^2)*spectralShellPairNorm kp km u := by
  filter_upwards [homogeneousSpectralLocalization_uniform_potential C hC] with n hn
  intro z r kp km k hr hk hp hm u
  have hr0 : 0 < r := by linarith [innerBoundaryRadius_bounds.1]
  apply spectralShellForcing_bound (n+radialInnerShootingThreshold)
    (radialMatchedProfile n z r) r kp km k C hr0 hk hp hm u
  exact (le_div_iff₀ (sq_pos_of_pos hr0)).mpr (by simpa only [mul_comm] using (hn z r hr).le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellForcingContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual two channel forcings on a positive shell. -/

open Set
namespace DefocusingNLS

theorem spectralShellForcing_continuousOn (m : ℕ) (R E : ℝ) (hR : 0<R)
    (Q : ℝ → ℂ) (u : ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hQ : ContinuousOn Q (Icc R E)) (hu : ContinuousOn u (Icc R E)) :
    ContinuousOn (fun r => spectralShellPlusForcing m (Q r) r (u r)) (Icc R E) ∧
      ContinuousOn (fun r => spectralShellMinusForcing m (Q r) r (u r)) (Icc R E) := by
  have hfac (h : ℝ) : ContinuousOn (homogeneousSpectralLocalizationFactor h) (Icc R E) := by
    intro r hr
    exact (homogeneousSpectralLocalizationFactor_hasDerivAt h r
      (hR.trans_le hr.1)).continuousAt.continuousWithinAt
  have hne (h r : ℝ) : homogeneousSpectralLocalizationFactor h r≠0 := Complex.exp_ne_zero _
  have hp := (hfac 1).div (hfac (-1)) (fun r _ => hne (-1) r)
  have hm := (hfac (-1)).div (hfac 1) (fun r _ => hne 1 r)
  have hD : ContinuousOn (fun r => spectralDiagonalCoefficient m (Q r)) (Icc R E) := by
    dsimp only [spectralDiagonalCoefficient]
    fun_prop
  have hC : ContinuousOn (fun r => spectralCrossCoefficient m (Q r)) (Icc R E) := by
    dsimp only [spectralCrossCoefficient]
    fun_prop
  constructor
  · exact (hD.mul hu.fst.fst).add ((hC.mul hp).mul hu.snd.fst)
  · exact (hD.star.mul hu.snd.fst).add ((hC.star.mul hm).mul hu.fst.fst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedShellBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual odd-power profile supplies all forcing estimates in the
coupled shell absorption argument. Only the scalar comparison data and the
remote outgoing condition remain at this interface. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_shell_boundary_absorb (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) →
      ∀ R E A kap B L : ℝ, innerBoundaryRadius < R → R ≤ E → 0 < kap →
      0 ≤ A → 0 ≤ B → (A+1)*(B/E+C/R)/kap^2 ≤ 1/2 →
      ∀ Sp Sm : SpectralScalarBoundarySystem R E A,
      (∀ t ∈ Icc R E, kap ≤ Sp.k t) → (∀ t ∈ Icc R E, kap ≤ Sm.k t) →
      ∀ q : ℝ → (ℂ × ℂ) × (ℂ × ℂ), ContinuousOn q (Icc R E) →
      (∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).1)
        (spectralScalarField (Sp.V t) (q t).1+
          (0,spectralShellPlusForcing (n+radialInnerShootingThreshold)
            (radialMatchedProfile n z t) t (q t))) t) →
      (∀ t ∈ Icc R E, HasDerivAt (fun s => (q s).2)
        (spectralScalarField (Sm.V t) (q t).2+
          (0,spectralShellMinusForcing (n+radialInnerShootingThreshold)
            (radialMatchedProfile n z t) t (q t))) t) →
      max ‖(q E).1.2-Sp.beta*(q E).1.1‖ ‖(q E).2.2-Sm.beta*(q E).2.1‖ ≤
        B/E*max ‖(q E).1.1‖ ‖(q E).2.1‖ →
      (∀ r ∈ Icc R E, spectralShellPairNorm (Sp.k r) (Sm.k r)
        (Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r) ≤ L) →
      ∀ r ∈ Icc R E,
        spectralShellPairNorm (Sp.k r) (Sm.k r) (q r) ≤ 2*L ∧
        spectralShellPairNorm (Sp.k r) (Sm.k r)
          (q r-(Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r)) ≤
            2*((A+1)*(B/E+C/R)/kap^2)*L := by
  filter_upwards [radialMatched_shell_forcing_bound C hC] with n hn
  intro z hX hz R E A kap B L hRb hRE hkap hA hB hsmall Sp Sm hkp hkm q hq hqp hqm hremote hext
  have hR : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hQ : ContinuousOn (radialMatchedProfile n z) (Icc R E) :=
    (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
      (fun t ht => hR.trans_le ht.1)
  have hfc := spectralShellForcing_continuousOn (n+radialInnerShootingThreshold) R E hR
    (radialMatchedProfile n z) q hQ hq
  exact spectralCoupled_boundary_absorb Sp Sm kap C B L hR hRE hkap hA hC.le hB hsmall
    hkp hkm q _ _ hq hfc.1 hfc.2 hqp hqm
    (fun t ht => (hn z t (Sp.k t) (Sm.k t) kap (hRb.trans_le ht.1)
      hkap (hkp t ht) (hkm t ht) (q t)).1)
    (fun t ht => (hn z t (Sp.k t) (Sm.k t) kap (hRb.trans_le ht.1)
      hkap (hkp t ht) (hkm t ht) (q t)).2) hremote hext

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRoot
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem spectralComplexSqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖^2=‖z‖ := by
  simpa only [norm_pow] using congrArg norm (spectralComplexSqrt_sq z)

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundaryErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full boundary and coupling error tends to zero as the remote
radius and the common scalar weight floor escape to infinity. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralBoundaryError_tendsto (E kap : ℕ → ℝ)
    (hE : Tendsto E atTop atTop) (hkap : Tendsto kap atTop atTop)
    (A B C R : ℝ) :
    Tendsto (fun n => (A+1)*(B/E n+C/R)/(kap n)^2) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => B/E n+C/R) atTop (𝓝 (C/R)) := by
    simpa only [mul_zero,zero_add,div_eq_mul_inv,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hE).const_mul B).add_const (C/R)
  have hk : Tendsto (fun n => ((kap n)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,inv_pow,zero_pow (by norm_num : 2 ≠ 0)] using
      (tendsto_inv_atTop_zero.comp hkap).pow 2
  simpa only [div_eq_mul_inv,mul_zero] using (hb.const_mul (A+1)).mul hk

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Turning radii escape in both high-parameter cases used in the paper. -/

open Filter
namespace DefocusingNLS

theorem spectralTurning_radius_bound (h b eta omega r : ℝ)
    (hh : |h|≤1) (hb : b≤1) (homega : 0≤omega) (hr : 0 < r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r=0) :
    eta/(1+omega) ≤ r^4/16+r^2 := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hden : 0<1+omega := by linarith
  have he : eta+99/4=r^4/16+(b-h*omega)*r^2 := by
    dsimp only [homogeneousSpectralLocalizationFrequency] at hz
    have hprod := congrArg (fun x : ℝ => x*r^2) hz
    field_simp at hprod
    nlinarith
  have hhw : -omega≤h*omega := by nlinarith [abs_le.mp hh]
  have hlow : eta ≤ r^4/16+(1+omega)*r^2 := by
    have hm := mul_le_mul_of_nonneg_right (show b-h*omega≤1+omega by linarith) hr2.le
    nlinarith
  apply (div_le_iff₀ hden).mpr
  have hrest : 0≤omega*(r^4/16) := by positivity
  nlinarith

theorem spectralTurning_radius_escape_caseI
    (h : ℝ) (hh : |h|≤1) (b eta omega r : ℕ → ℝ)
    (hescape : Tendsto (fun n => eta n/(1+omega n)) atTop atTop)
    (hdata : ∀ᶠ n in atTop, b n≤1 ∧ 0≤eta n ∧ 0≤omega n ∧ 0 < r n ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r n)=0) :
    Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let C := max B 1
  have hC : 0≤C := le_trans (by norm_num : (0 : ℝ)≤1) (le_max_right _ _)
  filter_upwards [hdata,hescape.eventually (eventually_gt_atTop (C^4/16+C^2))] with n hn he
  have hb := spectralTurning_radius_bound h (b n) (eta n) (omega n) (r n)
    hh hn.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  by_contra hrB
  have hrC : r n≤C := (le_of_not_ge hrB).trans (le_max_left _ _)
  have h2 := pow_le_pow_left₀ hn.2.2.2.1.le hrC 2
  have h4 := pow_le_pow_left₀ hn.2.2.2.1.le hrC 4
  linarith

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit construction of the unique positive turning radius and its
Airy scale for the actual radial frequency. -/

namespace DefocusingNLS

theorem spectralTurningRoot_data (h b eta omega : ℝ) (heta : 0 ≤ eta) :
    0 < spectralTurningRoot h b eta omega ∧
      homogeneousSpectralLocalizationFrequency h b eta omega (spectralTurningRoot h b eta omega) = 0 := by
  let t := b-h*omega
  let L := eta+99/4
  let Z := Real.sqrt (t^2+L/4)
  have hL : 0 < L := by dsimp only [L] <;> linarith
  have hD : 0 < t^2+L/4 := by positivity
  have hZ : Z^2 = t^2+L/4 := Real.sq_sqrt hD.le
  have habs : |t| < Z := (sq_lt_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).mp (by
    rw [sq_abs,hZ]
    linarith)
  have ht : t < Z := (le_abs_self t).trans_lt habs
  have harg : 0 < 8*(Z-t) := by positivity
  have hr : 0 < spectralTurningRoot h b eta omega := Real.sqrt_pos.mpr harg
  have hr2 : (spectralTurningRoot h b eta omega)^2 = 8*(Z-t) := Real.sq_sqrt harg.le
  refine ⟨hr,?_⟩
  let r := spectralTurningRoot h b eta omega
  have hpoly : r^4/16+t*r^2-L = 0 := by
    change (spectralTurningRoot h b eta omega)^4/16+t*(spectralTurningRoot h b eta omega)^2-L = 0
    rw [show (spectralTurningRoot h b eta omega)^4 = ((spectralTurningRoot h b eta omega)^2)^2 by ring,hr2]
    nlinarith
  have hmul : r^2*homogeneousSpectralLocalizationFrequency h b eta omega r = r^4/16+t*r^2-L := by
    dsimp only [homogeneousSpectralLocalizationFrequency,t,L]
    have hr' : r ≠ 0 := hr.ne'
    field_simp [hr']
    ring
  apply (mul_left_cancel₀ (pow_ne_zero 2 hr.ne'))
  rw [hmul,mul_zero,hpoly]

theorem spectralTurningRootScale_data (eta r : ℝ) (heta : 0 ≤ eta) (hr : 0 < r) :
    0 < spectralTurningRootScale eta r ∧
      spectralLiouvilleSlope eta r*(spectralTurningRootScale eta r)^3 = 1 := by
  have hs : 0 < spectralLiouvilleSlope eta r := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  refine ⟨inv_pos.mpr (Real.rpow_pos_of_pos hs _),?_⟩
  rw [spectralTurningRootScale,inv_pow,← Real.rpow_mul_natCast hs.le]
  norm_num
  exact mul_inv_cancel₀ hs.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootRemote
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit turn lies before half the natural remote radius. -/

namespace DefocusingNLS

theorem spectralTurningRoot_remote (ell : ℕ) (h b omega E : ℝ)
    (hh : |h| ≤ 1) (hb : 0 ≤ b) (hw : 0 ≤ omega) (hE : 0 < E)
    (hscale : E^2 = 256*max ((ell : ℝ)+1) omega) :
    2*spectralTurningRoot h b ((ell : ℝ)*(ell+10)) omega ≤ E := by
  let S := max ((ell : ℝ)+1) omega
  let r := E/2
  let L := (ell : ℝ)*(ell+10)+99/4
  have hell : 0 ≤ (ell : ℝ) := Nat.cast_nonneg ell
  have hS : 1 ≤ S := le_trans (by linarith) (le_max_left _ _)
  have hwS : omega ≤ S := le_max_right _ _
  have hr : 0 < r := by dsimp only [r] <;> positivity
  have hr2 : r^2 = 64*S := by dsimp only [r,S] <;> nlinarith [hscale]
  have hL : L ≤ 25*S^2 := by
    have he : ((ell : ℝ)+1)^2 ≤ S^2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr (le_max_left _ _)
    dsimp only [L]
    nlinarith
  have hhw : h*omega ≤ omega := by nlinarith [abs_le.mp hh]
  have hprod : h*omega*r^2 ≤ S*r^2 :=
    mul_le_mul_of_nonneg_right (hhw.trans hwS) (sq_nonneg r)
  have hbr : 0 ≤ b*r^2 := mul_nonneg hb (sq_nonneg r)
  have hid : r^2*homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r = r^4/16+b*r^2-h*omega*r^2-L := by
    dsimp only [homogeneousSpectralLocalizationFrequency,L]
    field_simp [hr.ne']
  have hF : 0 < homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r := by
    have hS2 : 0 < S^2 := sq_pos_of_pos (by linarith)
    have hr4 : r^4 = (64*S)^2 := by rw [show r^4 = (r^2)^2 by ring,hr2]
    have hp : 0 < r^2*homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega r := by
      rw [hid,hr4]
      rw [hr2] at hprod
      nlinarith
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp hp
  obtain ⟨ht,htF⟩ := spectralTurningRoot_data h b ((ell : ℝ)*(ell+10)) omega (by positivity)
  have hlt : spectralTurningRoot h b ((ell : ℝ)*(ell+10)) omega < r := by
    by_contra hn
    have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b
      ((ell : ℝ)*(ell+10)) omega (by positivity)).monotoneOn hr ht (le_of_not_gt hn)
    rw [htF] at hm
    exact (not_le_of_gt hF) hm
  dsimp only [r] at hlt
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCaseIData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual turning data for an angular-dominated parameter sequence. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningRoot_caseI_data
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma E : ℕ → ℝ)
    (hh : h^2 = 1)
    (hescape : Tendsto (fun n => ((ell n : ℝ)*(ell n+10))/(1+omega n)) atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1 ∧ 0 ≤ omega n ∧
      |gamma n| ≤ 8 ∧ 0 < E n ∧ (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    let r₀ := fun n => spectralTurningRoot h (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
    let d := fun n => spectralTurningRootScale ((ell n : ℝ)*(ell n+10)) (r₀ n)
    Tendsto r₀ atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, 0 < d n) ∧
      ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
        |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
        (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
        homogeneousSpectralLocalizationFrequency h (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
        spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1 := by
  dsimp only
  let r₀ := fun n => spectralTurningRoot h (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
  let d := fun n => spectralTurningRootScale ((ell n : ℝ)*(ell n+10)) (r₀ n)
  have hr : ∀ n, 0 < r₀ n ∧ homogeneousSpectralLocalizationFrequency h (b n)
      ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 := fun n =>
    spectralTurningRoot_data h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (by positivity)
  have hd : ∀ n, 0 < d n ∧ spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10))
      (r₀ n)*(d n)^3 = 1 := fun n =>
    spectralTurningRootScale_data _ _ (by positivity) (hr n).1
  have hha : |h| ≤ 1 := by
    rcases sq_eq_one_iff.mp hh with rfl | rfl <;> norm_num
  have hrTop : Tendsto r₀ atTop atTop := spectralTurning_radius_escape_caseI h hha b
    (fun n => (ell n : ℝ)*(ell n+10)) omega r₀ hescape (by
      filter_upwards [hdata] with n hn
      exact ⟨hn.2.1,by positivity,hn.2.2.1,(hr n).1,(hr n).2⟩)
  have hd0 : Tendsto d atTop (𝓝 0) := spectralTurningScale_tendsto
    (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hrTop (Eventually.of_forall (fun n =>
      ⟨(hr n).1,(hd n).1.le,by positivity,(hd n).2⟩))
  refine ⟨hrTop,hd0,fun n => (hd n).1,?_⟩
  filter_upwards [hdata] with n hn
  exact ⟨(hr n).1,(hd n).1.le,hn.1,hn.2.1,hn.2.2.2.1,
    spectralTurningRoot_remote (ell n) h (b n) (omega n) (E n) hha hn.1 hn.2.2.1
      hn.2.2.2.2.1 hn.2.2.2.2.2,hn.2.2.2.2.2,(hr n).2,(hd n).2⟩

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTerminalUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal uniqueness for the actual scalar comparison equation, using
the two normalized solutions and their conserved Wronskians. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_unique_left (a b : ℝ) (hab : a ≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Ioo a b, HasDerivAt p (spectralScalarField (V t) (p t)) t)
    (hinit : q b = p b) : q a = p a := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV (1,0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,1)
  have hqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD
    (fun t ht => hUD t ⟨ht.1.le,ht.2.le⟩)
  have hpU := spectralScalarWronskian_eq a b hab V p U hp hU.continuousOn hpD
    (fun t ht => hUD t ⟨ht.1.le,ht.2.le⟩)
  have hDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq
    (fun t ht => hDD t ⟨ht.1.le,ht.2.le⟩) hqD
  have hDp := spectralScalarWronskian_eq a b hab V D p hD.continuousOn hp
    (fun t ht => hDD t ⟨ht.1.le,ht.2.le⟩) hpD
  have he1 : spectralScalarWronskian (q a) (U a) = spectralScalarWronskian (p a) (U a) := by
    rw [← hqU,← hpU,hinit]
  have he2 : spectralScalarWronskian (D a) (q a) = spectralScalarWronskian (D a) (p a) := by
    rw [← hDq,← hDp,hinit]
  rw [hUa] at he1
  rw [hDa] at he2
  apply Prod.ext
  · simpa [spectralScalarWronskian] using he1
  · simpa [spectralScalarWronskian] using he2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSqrtApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem spectralTurning_forbidden_far (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    r₀^2/32≤-homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    spectralLiouvilleSlope eta r≤
      4*(-homogeneousSpectralLocalizationFrequency h b eta omega r)/r := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hr02 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hsq : 4*r^2 ≤ r₀^2 := by nlinarith
  let L := eta+99/4
  have hL : 0≤L := by dsimp only [L] <;> positivity
  have hdiv : 4*L/r₀^2≤L/r^2 := by
    apply (div_le_div_iff₀ hr02 hr2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hL]
  have hdiv' : 4*(L/r₀^2)≤L/r^2 := by simpa only [mul_div_assoc] using hdiv
  have hterm : 0≤L/r₀^2 := div_nonneg hL hr02.le
  have he : homogeneousSpectralLocalizationFrequency h b eta omega r=
      r^2/16-r₀^2/16+L/r₀^2-L/r^2 := by
    rw [spectralTurningFrequency_identity h b eta omega r₀ r hr₀.ne' hr.ne' hz]
    dsimp only [L]
    field_simp
    ring
  constructor
  · rw [he]
    linarith only [hsq,hdiv',hterm,hr02]
  · apply (le_div_iff₀ hr).mpr
    have hg : spectralLiouvilleSlope eta r*r=r^2/8+2*L/r^2 := by
      dsimp only [spectralLiouvilleSlope,L]
      field_simp [hr.ne']
    rw [hg,he]
    simp only [mul_div_assoc]
    linarith only [hsq,hdiv',hterm,hr02]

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningInnerCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing comparison enters the fixed inner Robin cone along
an escaping subsequence. Its turning coefficients and small-error hypotheses
are all supplied by the preceding construction. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_relative_cone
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
      ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
        let p := spectralLiouvilleMomentum (-1) h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) R
        (q (φ n) R).1 ≠ 0 ∧
          ‖(q (φ n) R).2+(p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) R : ℂ)/
            (4*p^2))*(q (φ n) R).1‖ ≤ eps*‖p‖*‖(q (φ n) R).1‖ := by
  obtain ⟨q,φ,hφ,hq,hbounds⟩ := spectralTurning_outgoing_relative_bounds
    ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  refine ⟨q,φ,hφ,hq,?_⟩
  intro eps heps
  obtain ⟨M,_,hM⟩ := hbounds eps heps
  exact hM.mono (fun _ hn => hn.1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningBoundarySlope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The turning-channel logarithmic derivative estimate applies to every
comparison solution with the normalized outgoing terminal data. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_normalized_slope
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
      ∀ U : ℝ → ℂ × ℂ, ContinuousOn U (Icc R (E (φ n))) →
      (∀ r ∈ Icc R (E (φ n)), HasDerivAt U (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ))
        (U r)) r) →
      U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
        (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) →
      let p := spectralLiouvilleMomentum (-1) h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) R
      (U R).1 ≠ 0 ∧
        ‖(U R).2/(U R).1+(p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) R : ℂ)/(4*p^2))‖ ≤
          eps*‖p‖ := by
  obtain ⟨q,φ,hφ,hq,hcone⟩ := spectralTurning_outgoing_relative_cone
    ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  refine ⟨φ,hφ,?_⟩
  intro eps heps
  filter_upwards [hcone eps heps,hφ.tendsto_atTop.eventually hq,
    hφ.tendsto_atTop.eventually hdata,
    (hr₀.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R)] with n hcn hqn hdn hlarge
  intro U hUc hUD hUE
  change R ≤ r₀ (φ n) at hlarge
  have hRE : R ≤ E (φ n) := by linarith [hdn.1,hdn.2.2.2.2.2.1]
  let V := fun r => (homogeneousSpectralLocalizationFrequency h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)
  have hV : ContinuousOn V (Icc R (E (φ n))) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun r hr =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r
        (hR.trans_le hr.1)).continuousAt.continuousWithinAt)).add continuousOn_const
  have heq : q (φ n) R = U R := spectralScalar_unique_left R (E (φ n)) hRE V hV
    (q (φ n)) U hqn.1.continuousOn hUc
    (fun r hr => hqn.2.2.2 r ⟨hr.1.le,hr.2.le⟩)
    (fun r hr => hUD r ⟨hr.1.le,hr.2.le⟩) (hqn.2.1.trans hUE.symm)
  dsimp only at hcn ⊢
  rw [heq] at hcn
  refine ⟨hcn.1,?_⟩
  let p := spectralLiouvilleMomentum (-1) h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) R
  let c := p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) R : ℂ)/(4*p^2)
  change ‖(U R).2/(U R).1+c‖ ≤ eps*‖p‖
  rw [show (U R).2/(U R).1+c = ((U R).2+c*(U R).1)/(U R).1 by
    field_simp [hcn.1]]
  rw [norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hcn.1)).mpr hcn.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRobinCoercive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-shell growing cone gives a strictly inward logarithmic
slope for the scalar outgoing comparison. -/

namespace DefocusingNLS

theorem spectralRobin_ratio_coercive (p : ℂ) (u : ℂ × ℂ) (hu : u.1 ≠ 0)
    (hp : (2/3 : ℝ)*‖p‖ ≤ p.re)
    (hclose : ‖u.2+p*u.1‖ ≤ (5/8 : ℝ)*‖p‖*‖u.1‖) :
    (u.2/u.1).re ≤ -(1/24 : ℝ)*‖p‖ := by
  have hv : 0 < ‖u.1‖ := norm_pos_iff.mpr hu
  have he : u.2/u.1+p = (u.2+p*u.1)/u.1 := by field_simp
  have hn : ‖u.2/u.1+p‖ ≤ (5/8 : ℝ)*‖p‖ := by
    rw [he,norm_div]
    exact (div_le_iff₀ hv).mpr hclose
  have hr := (Complex.re_le_norm (u.2/u.1+p)).trans hn
  rw [Complex.add_re] at hr
  linarith

theorem spectralTurning_inner_robin_coercive (h b eta omega gamma r₀ R : ℝ)
    (heta : 0 ≤ eta) (hr₀ : 0 < r₀) (hR : 0 < R) (hRh : R ≤ r₀/2)
    (hlarge : 64 ≤ r₀*R)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀ = 0)
    (u : ℂ × ℂ) (hu : u.1 ≠ 0)
    (hcone :
      let p := spectralLiouvilleMomentum (-1) h b eta omega gamma R
      ‖u.2+(p-(spectralLiouvilleSlope eta R : ℂ)/(4*p^2))*u.1‖ ≤
        (1/2 : ℝ)*‖p‖*‖u.1‖) :
    (u.2/u.1).re ≤ -(1/24 : ℝ)*‖spectralLiouvilleMomentum (-1) h b eta omega gamma R‖ := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega R
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma R
  let g := spectralLiouvilleSlope eta R
  obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ R heta hr₀ hR hRh hz
  have hFp : 0 < -F := by dsimp only [F] <;> nlinarith [sq_pos_of_pos hr₀]
  have he : spectralWKBSquaredMomentum (-1) F gamma = ((-F : ℝ) : ℂ)+Complex.I*((-gamma : ℝ) : ℂ) := by
    dsimp only [spectralWKBSquaredMomentum]
    push_cast
    ring
  have hre : (2/3 : ℝ)*‖p‖ ≤ p.re := by
    dsimp only [p,spectralLiouvilleMomentum]
    rw [he]
    exact spectralComplexSqrt_re_two_thirds (-F) (-gamma) hFp
  have hsq : ‖p‖^2 = ‖spectralWKBSquaredMomentum (-1) F gamma‖ := spectralComplexSqrt_norm_sq _
  have hnorm : -F ≤ ‖p‖^2 := (neg_le_abs F).trans (by
    rw [hsq]
    exact spectralWKBSquaredMomentum_norm_lower (-1) F gamma (by norm_num))
  have hplower : r₀/8 ≤ ‖p‖ := by nlinarith [norm_nonneg p]
  have hpn : 0 < ‖p‖ := lt_of_lt_of_le (by positivity : 0 < r₀/8) hplower
  have hRp : 8 ≤ R*‖p‖ := by
    have hh := mul_le_mul_of_nonneg_left hplower hR.le
    nlinarith
  have hg : 0 ≤ g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hgBound : g ≤ 4*‖p‖^2/R :=
    hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hR.le)
  have hc : ‖(g : ℂ)/(4*p^2)‖ ≤ ‖p‖/8 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 4*‖p‖^2)).mpr
    have hgR := (le_div_iff₀ hR).mp hgBound
    have hmult := mul_le_mul_of_nonneg_left hRp (by positivity : 0 ≤ ‖p‖^2)
    nlinarith
  apply spectralRobin_ratio_coercive p u hu hre
  have hrep : u.2+p*u.1 = (u.2+(p-(g : ℂ)/(4*p^2))*u.1)+((g : ℂ)/(4*p^2))*u.1 := by ring
  rw [hrep]
  calc
    _ ≤ ‖u.2+(p-(g : ℂ)/(4*p^2))*u.1‖+‖((g : ℂ)/(4*p^2))*u.1‖ := norm_add_le _ _
    _ ≤ (1/2 : ℝ)*‖p‖*‖u.1‖+(‖p‖/8)*‖u.1‖ := by
      rw [norm_mul]
      exact add_le_add hcone (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningBoundaryCoercive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every normalized outgoing scalar comparison has a strictly inward
logarithmic slope on a fixed inner sphere along an escaping turn. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_normalized_inward
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      ∀ U : ℝ → ℂ × ℂ, ContinuousOn U (Icc R (E (φ n))) →
      (∀ r ∈ Icc R (E (φ n)), HasDerivAt U (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ))
        (U r)) r) →
      U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
        (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) →
      ((U R).2/(U R).1).re ≤ -(1/24 : ℝ)*‖spectralLiouvilleMomentum (-1) h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) R‖ := by
  obtain ⟨φ,hφ,hslope⟩ := spectralTurning_normalized_slope
    ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hslope (1/2) (by norm_num),hφ.tendsto_atTop.eventually hdata,
    (hr₀.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop (max (2*R) (64/R)))]
    with n hsn hdn hlarge
  intro U hUc hUD hUE
  obtain ⟨hU0,hUn⟩ := hsn U hUc hUD hUE
  change max (2*R) (64/R) ≤ r₀ (φ n) at hlarge
  have hRh : R ≤ r₀ (φ n)/2 := by linarith [(le_max_left (2*R) (64/R)).trans hlarge]
  have h64 : 64 ≤ r₀ (φ n)*R := by
    have hh := mul_le_mul_of_nonneg_right ((le_max_right (2*R) (64/R)).trans hlarge) hR.le
    rwa [div_mul_cancel₀ _ hR.ne'] at hh
  apply spectralTurning_inner_robin_coercive h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
    (omega (φ n)) (gamma (φ n)) (r₀ (φ n)) R (by positivity) hdn.1 hR hRh h64
    hdn.2.2.2.2.2.2.2.1 (U R) hU0
  let p := spectralLiouvilleMomentum (-1) h (b (φ n))
    ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) R
  let c := p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) R : ℂ)/(4*p^2)
  change ‖(U R).2+c*(U R).1‖ ≤ (1/2 : ℝ)*‖p‖*‖(U R).1‖
  rw [show (U R).2+c*(U R).1 = ((U R).2/(U R).1+c)*(U R).1 by field_simp [hU0]]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hUn (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRegularizedWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous positive frequency weight agrees with the WKB weight away
from the turn and remains nondegenerate on the scaled central interval. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have hs := spectralComplexSqrt_norm_sq z
  have hr := Real.sq_sqrt (norm_nonneg z)
  nlinarith [norm_nonneg (Complex.sqrt z),Real.sqrt_nonneg ‖z‖]

theorem spectralTurningRegularizedWeight_eq_wkb (h b eta omega gamma d r : ℝ)
    (hweight : (Real.sqrt d)⁻¹ ≤
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have he : Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ =
      Real.sqrt (Real.sqrt ‖(homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+
        Complex.I*(gamma : ℂ)‖) := by
    simp only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
      one_mul,spectralComplexSqrt_norm]
  rw [he] at hweight ⊢
  exact max_eq_right hweight


theorem spectralTurningRegularizedWeight_eq_of_frequency
    (h b eta omega gamma d r : ℝ) (hd : 0 < d)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega r|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  let z : ℂ := (homogeneousSpectralLocalizationFrequency h b eta omega r : ℂ)+Complex.I*(gamma : ℂ)
  have hz : |homogeneousSpectralLocalizationFrequency h b eta omega r| ≤ ‖z‖ := by
    simpa only [z,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralWKBSquaredMomentum_norm_lower 1 (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma (by norm_num)
  have hn : 1 ≤ ‖(d : ℂ)^2*z‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact hlarge.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg d))
  have hs : 1 ≤ Real.sqrt d*Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
    have he := spectralComplexSqrt_scaled_weight d hd.le z
    have hroot := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn)
    simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,z,← he] using hroot
  apply spectralTurningRegularizedWeight_eq_wkb
  exact (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hd)).mpr (by simpa only [mul_comm] using hs)


theorem spectralLiouville_weight_sign (sign h b eta omega gamma r : ℝ) (hs : sign^2 = 1) :
    Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖ =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have habs : |sign| = 1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  simp only [spectralLiouvilleMomentum,spectralComplexSqrt_norm,spectralWKBSquaredMomentum,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,habs,Complex.ofReal_one,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Monotonicity of the actual frequency identifies the regularized norm
with the WKB norm on each outer interval. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningRegularizedWeight_left (h b eta omega gamma d a r : ℝ)
    (hd : 0 < d) (heta : 0 ≤ eta) (hr : 0 < r) (ha : 0 < a) (hra : r ≤ a)
    (hFa : homogeneousSpectralLocalizationFrequency h b eta omega a ≤ 0)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega a|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum (-1) h b eta omega gamma r‖ := by
  have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta).monotoneOn hr ha hra
  have hFr := hm.trans hFa
  have habs : |homogeneousSpectralLocalizationFrequency h b eta omega a| ≤
      |homogeneousSpectralLocalizationFrequency h b eta omega r| := by
    rw [abs_of_nonpos hFa,abs_of_nonpos hFr]
    linarith
  have he := spectralTurningRegularizedWeight_eq_of_frequency h b eta omega gamma d r hd
    (hlarge.trans (mul_le_mul_of_nonneg_left habs (sq_nonneg d)))
  exact he.trans (spectralLiouville_weight_sign (-1) h b eta omega gamma r (by norm_num)).symm

theorem spectralTurningRegularizedWeight_right (h b eta omega gamma d a r : ℝ)
    (hd : 0 < d) (heta : 0 ≤ eta) (hr : 0 < r) (ha : 0 < a) (har : a ≤ r)
    (hFa : 0 ≤ homogeneousSpectralLocalizationFrequency h b eta omega a)
    (hlarge : 1 ≤ d^2*|homogeneousSpectralLocalizationFrequency h b eta omega a|) :
    spectralTurningRegularizedWeight h b eta omega gamma d r =
      Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖ := by
  have hm := (homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta).monotoneOn ha hr har
  have hFr := hFa.trans hm
  have habs : |homogeneousSpectralLocalizationFrequency h b eta omega a| ≤
      |homogeneousSpectralLocalizationFrequency h b eta omega r| := by
    rwa [abs_of_nonneg hFa,abs_of_nonneg hFr]
  exact spectralTurningRegularizedWeight_eq_of_frequency h b eta omega gamma d r hd
    (hlarge.trans (mul_le_mul_of_nonneg_left habs (sq_nonneg d)))

theorem spectralTurningCoefficient_real_error (h b eta omega gamma r₀ d xi : ℝ)
    (herr : ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)‖ ≤ 1) :
    |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi| ≤ 1 := by
  have hh := (Complex.abs_re_le_norm (spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ))).trans herr
  simpa only [spectralTurningCoefficient,Complex.sub_re,Complex.mul_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    sub_zero,add_zero] using hh


theorem spectralTurning_regularized_outer_weights
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G : ℝ) (hM : 2 ≤ M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1) :
    ∀ᶠ n in atTop,
      (∀ r : ℝ, 0 < r → r ≤ r₀ n-d n*M →
        spectralTurningRegularizedWeight h (b n) (eta n) (omega n) (gamma n) (d n) r =
          Real.sqrt ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) r‖) ∧
      (∀ r : ℝ, r₀ n+d n*M ≤ r →
        spectralTurningRegularizedWeight h (b n) (eta n) (omega n) (gamma n) (d n) r =
          Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n) (gamma n) r‖) := by
  have hM0 : 0 ≤ M := by linarith
  have hu := spectralTurningCoefficient_uniform_limit h b eta omega gamma r₀ d M G hM0 hr₀ hdata
  filter_upwards [hdata,(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)] with n hn hc
  have hd : 0 < d n := by
    apply lt_of_le_of_ne hn.2.1
    intro he
    have hh := hn.2.2.2.2.2
    rw [← he] at hh
    norm_num at hh
  have hleft := spectralTurningCoefficient_real_error h (b n) (eta n) (omega n) (gamma n)
    (r₀ n) (d n) (-M) (by
      simpa only [dist_eq_norm,norm_sub_rev] using (hc (-M) ⟨le_rfl,by linarith⟩).le)
  have hright := spectralTurningCoefficient_real_error h (b n) (eta n) (omega n) (gamma n)
    (r₀ n) (d n) M (by
      simpa only [dist_eq_norm,norm_sub_rev] using (hc M ⟨by linarith,le_rfl⟩).le)
  have heq : r₀ n+d n*(-M) = r₀ n-d n*M := by ring
  rw [heq] at hleft
  have hFl : homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n-d n*M) ≤ 0 := by
    nlinarith [abs_le.mp hleft,sq_nonneg (d n)]
  have hFr : 0 ≤ homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n+d n*M) := by
    nlinarith [abs_le.mp hright,sq_nonneg (d n)]
  have hLargeL : 1 ≤ (d n)^2*|homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n-d n*M)| := by
    rw [abs_of_nonpos hFl]
    nlinarith [abs_le.mp hleft]
  have hLargeR : 1 ≤ (d n)^2*|homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n+d n*M)| := by
    rw [abs_of_nonneg hFr]
    nlinarith [abs_le.mp hright]
  refine ⟨?_,?_⟩
  · intro r hr hra
    exact spectralTurningRegularizedWeight_left h (b n) (eta n) (omega n) (gamma n)
      (d n) (r₀ n-d n*M) r hd hn.2.2.1 hr (hr.trans_le hra) hra hFl hLargeL
  · intro r har
    have ha : 0 < r₀ n+d n*M := by nlinarith [hn.1]
    exact spectralTurningRegularizedWeight_right h (b n) (eta n) (omega n) (gamma n)
      (d n) (r₀ n+d n*M) r hd hn.2.2.1 (ha.trans_le har) ha har hFr hLargeR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningInwardSystem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual normalized turning comparison has an inward boundary slope
in the same regularized norm used by the coupled Green estimate. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_inward_systems
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ), StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop,
      ∃ S : SpectralScalarBoundarySystem R (E (φ n)) K,
        S.k = spectralTurningRegularizedWeight h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n)) (d (φ n)) ∧
        S.V = (fun r => (homogeneousSpectralLocalizationFrequency h (b (φ n))
          ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)) ∧
        S.beta = (h : ℂ)*Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency h
          (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))) : ℂ) ∧
        (∀ z : ℂ, ∀ r ∈ Icc R (E (φ n)),
          spectralShellNorm (S.k r) (S.extension z r) ≤ J*S.k R*‖z‖) ∧
        ((S.U R).2/(S.U R).1).re ≤ -(1/24 : ℝ)*(S.k R)^2 ∧
        S.U (E (φ n)) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))))) := by
  have hddata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧
      0 ≤ (ell n : ℝ)*(ell n+10) ∧ |gamma n| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency h (b n) ((ell n : ℝ)*(ell n+10))
        (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*((ell n : ℝ)*(ell n+10)+99/4)/(r₀ n)^3)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.1,hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hd0 := spectralTurningScale_tendsto (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hr₀
    (hddata.mono (fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hout := spectralTurning_regularized_outer_weights h b
    (fun n => (ell n : ℝ)*(ell n+10)) omega gamma r₀ d 2 8 (by norm_num) hr₀ hddata
  have hinner : ∀ᶠ n in atTop,
      (spectralTurningRegularizedWeight h (b n) ((ell n : ℝ)*(ell n+10))
        (omega n) (gamma n) (d n) R)^2 =
      ‖spectralLiouvilleMomentum (-1) h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) R‖ := by
    filter_upwards [hout,hr₀.eventually (eventually_ge_atTop (R+2)),
      hd0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hr hd
    rw [hn.1 R hR (by linarith),Real.sq_sqrt (norm_nonneg _)]
  obtain ⟨φ,hφ,hin⟩ := spectralTurning_normalized_inward ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  obtain ⟨ψ,K,J,hψ,hK,hJ,hsys⟩ := spectralTurning_boundary_systems
    (ell ∘ φ) h (b ∘ φ) (omega ∘ φ) (gamma ∘ φ) (r₀ ∘ φ) (d ∘ φ) (E ∘ φ) R hh hR
    (hr₀.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hdata)
  refine ⟨φ ∘ ψ,K,J,hφ.comp hψ,hK,hJ,?_⟩
  filter_upwards [hsys,hψ.tendsto_atTop.eventually hin,
    (hφ.comp hψ).tendsto_atTop.eventually hinner] with n hsn hinn hkn
  obtain ⟨S,hk,hV,hbeta,hUE,hext⟩ := hsn
  refine ⟨S,hk,hV,hbeta,hext,?_,hUE⟩
  have hi := hinn S.U S.continuous_U (by simpa only [hV,Function.comp_def] using S.ode_U) hUE
  rw [hk]
  simp only [Function.comp_def] at hkn ⊢
  rw [hkn]
  exact hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The comparison data needed by the actual two-channel argument. -/

open Set Filter Topology
namespace DefocusingNLS

theorem SpectralTurningComparison.withBound {R E K : ℝ}
    {S : SpectralScalarBoundarySystem R E K} {J h b eta omega gamma d : ℝ}
    (hs : SpectralTurningComparison S J h b eta omega gamma d)
    (K' J' : ℝ) (hK : K ≤ K') (hJ : J ≤ J') :
    SpectralTurningComparison (S.withBound K' hK) J' h b eta omega gamma d := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
  intro z r hr
  exact (hs.2.2.2.1 z r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ
      (S.positive_k R ⟨le_rfl,hr.1.trans hr.2⟩).le) (norm_nonneg _))

theorem spectralTurning_comparisons
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : SpectralTurningFamilyData ell h b omega gamma r₀ d E) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ), StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop,
      ∃ S : SpectralScalarBoundarySystem R (E (φ n)) K,
        SpectralTurningComparison S J h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) (d (φ n)) :=
  spectralTurning_inward_systems ell h b omega gamma r₀ d E R hh hR hr₀ hdata

theorem spectralTurning_paired_comparisons
    (ell : ℕ → ℕ) (b omega gamma rp rm dp dm E : ℕ → ℝ) (R : ℝ)
    (hR : 0 < R) (hrp : Tendsto rp atTop atTop) (hrm : Tendsto rm atTop atTop)
    (hp : SpectralTurningFamilyData ell 1 b omega gamma rp dp E)
    (hm : SpectralTurningFamilyData ell (-1) b omega (-gamma) rm dm E) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ), StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ n in atTop,
      ∃ Sp Sm : SpectralScalarBoundarySystem R (E (φ n)) K,
        SpectralTurningComparison Sp J 1 (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) (dp (φ n)) ∧
        SpectralTurningComparison Sm J (-1) (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (-gamma (φ n)) (dm (φ n)) := by
  obtain ⟨φ,Kp,Jp,hφ,hKp,hJp,hplus⟩ := spectralTurning_comparisons ell 1 b omega gamma rp dp E R
    (by norm_num) hR hrp hp
  obtain ⟨ψ,Km,Jm,hψ,hKm,hJm,hminus⟩ := spectralTurning_comparisons (ell ∘ φ) (-1)
    (b ∘ φ) (omega ∘ φ) ((-gamma) ∘ φ) (rm ∘ φ) (dm ∘ φ) (E ∘ φ) R
    (by norm_num) hR (hrm.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hm)
  refine ⟨φ ∘ ψ,max Kp Km,max Jp Jm,hφ.comp hψ,hKp.trans (le_max_left _ _),
    hJp.trans (le_max_left _ _),?_⟩
  filter_upwards [hψ.tendsto_atTop.eventually hplus,hminus] with n hpn hmn
  obtain ⟨Sp,hsp⟩ := hpn
  obtain ⟨Sm,hsm⟩ := hmn
  exact ⟨Sp.withBound (max Kp Km) (le_max_left _ _),
    Sm.withBound (max Kp Km) (le_max_right _ _),
    hsp.withBound _ _ (le_max_left _ _) (le_max_left _ _),
    hsm.withBound _ _ (le_max_right _ _) (le_max_right _ _)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningWeightEscape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regularized weight has a spatially uniform lower bound tending to
infinity, even at the moving turning point. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_weight_floor_tendsto (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hdpos : ∀ᶠ n in atTop, 0 < d n) :
    Tendsto (fun n => (Real.sqrt (d n))⁻¹) atTop atTop := by
  have hs : Tendsto (fun n => Real.sqrt (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hd
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hs,hdpos.mono (fun n hn => Real.sqrt_pos.mpr hn)⟩

theorem spectralTurning_weight_floor (h b eta omega gamma d r : ℝ) :
    (Real.sqrt d)⁻¹ ≤ spectralTurningRegularizedWeight h b eta omega gamma d r :=
  le_max_left _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPairWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single weight floor works for both turning channels. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurning_pair_floor (dp dm : ℝ) (hp : 0 < dp) (hm : 0 < dm) :
    (Real.sqrt (dp+dm))⁻¹ ≤ (Real.sqrt dp)⁻¹ ∧
      (Real.sqrt (dp+dm))⁻¹ ≤ (Real.sqrt dm)⁻¹ := by
  exact ⟨inv_anti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt (by linarith)),
    inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (by linarith))⟩

theorem spectralTurning_pair_floor_tendsto (dp dm : ℕ → ℝ)
    (hp : Tendsto dp atTop (𝓝 0)) (hm : Tendsto dm atTop (𝓝 0))
    (hpp : ∀ᶠ n in atTop, 0 < dp n) (hmp : ∀ᶠ n in atTop, 0 < dm n) :
    Tendsto (fun n => (Real.sqrt (dp n+dm n))⁻¹) atTop atTop := by
  apply spectralTurning_weight_floor_tendsto
  · simpa only [add_zero] using hp.add hm
  · filter_upwards [hpp,hmp] with n hn hn'
    exact add_pos hn hn'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCaseIComparisons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both channels have inward comparisons with a common diverging weight
floor when angular degree dominates the imaginary spectral parameter. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralCaseI_comparisons
    (ell : ℕ → ℕ) (b omega gamma E : ℕ → ℝ) (R : ℝ) (hR : 0 < R)
    (hescape : Tendsto (fun n => ((ell n : ℝ)*(ell n+10))/(1+omega n)) atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1 ∧ 0 ≤ omega n ∧
      |gamma n| ≤ 8 ∧ 0 < E n ∧ (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n)) :
    ∃ (φ : ℕ → ℕ) (K J : ℝ) (kap : ℕ → ℝ),
      StrictMono φ ∧ 0 ≤ K ∧ 0 ≤ J ∧ Tendsto kap atTop atTop ∧
      ∀ᶠ n in atTop,
        (∀ r ∈ Ioc 0 R,
          homogeneousSpectralLocalizationFrequency 1 (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r ≤ 0 ∧
          homogeneousSpectralLocalizationFrequency (-1) (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r ≤ 0) ∧
        ∃ Sp Sm : SpectralScalarBoundarySystem R (E (φ n)) K,
          Sp.V = (fun r => (homogeneousSpectralLocalizationFrequency 1 (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*(gamma (φ n) : ℂ)) ∧
          Sm.V = (fun r => (homogeneousSpectralLocalizationFrequency (-1) (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) r : ℂ)+Complex.I*((-gamma (φ n)) : ℂ)) ∧
          Sp.beta = Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))) : ℂ) ∧
          Sm.beta = -Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (E (φ n))) : ℂ) ∧
          (∀ r ∈ Icc R (E (φ n)), kap n ≤ Sp.k r) ∧
          (∀ r ∈ Icc R (E (φ n)), kap n ≤ Sm.k r) ∧
          (∀ z : ℂ, ∀ r ∈ Icc R (E (φ n)),
            spectralShellNorm (Sp.k r) (Sp.extension z r) ≤ J*Sp.k R*‖z‖) ∧
          (∀ z : ℂ, ∀ r ∈ Icc R (E (φ n)),
            spectralShellNorm (Sm.k r) (Sm.extension z r) ≤ J*Sm.k R*‖z‖) ∧
          ((Sp.U R).2/(Sp.U R).1).re ≤ -(1/24 : ℝ)*(Sp.k R)^2 ∧
          ((Sm.U R).2/(Sm.U R).1).re ≤ -(1/24 : ℝ)*(Sm.k R)^2 := by
  let eta := fun n => (ell n : ℝ)*(ell n+10)
  let rp := fun n => spectralTurningRoot 1 (b n) (eta n) (omega n)
  let rm := fun n => spectralTurningRoot (-1) (b n) (eta n) (omega n)
  let dp := fun n => spectralTurningRootScale (eta n) (rp n)
  let dm := fun n => spectralTurningRootScale (eta n) (rm n)
  obtain ⟨hrp,hdp,hdpp,hpd⟩ := spectralTurningRoot_caseI_data ell 1 b omega gamma E
    (by norm_num) hescape hdata
  obtain ⟨hrm,hdm,hdmp,hmd⟩ := spectralTurningRoot_caseI_data ell (-1) b omega (-gamma) E
    (by norm_num) hescape (by simpa only [Pi.neg_apply,abs_neg] using hdata)
  obtain ⟨φ,K,J,hφ,hK,hJ,hpair⟩ := spectralTurning_paired_comparisons ell b omega gamma
    rp rm dp dm E R hR hrp hrm hpd hmd
  let kap := fun n => (Real.sqrt (dp (φ n)+dm (φ n)))⁻¹
  have hkap : Tendsto kap atTop atTop :=
    (spectralTurning_pair_floor_tendsto dp dm hdp hdm
      (Eventually.of_forall hdpp) (Eventually.of_forall hdmp)).comp hφ.tendsto_atTop
  refine ⟨φ,K,J,kap,hφ,hK,hJ,hkap,?_⟩
  filter_upwards [hpair,(hrp.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R),
    (hrm.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R)] with n hn hRp hRm
  obtain ⟨Sp,Sm,hsp,hsm⟩ := hn
  have hfloor := spectralTurning_pair_floor (dp (φ n)) (dm (φ n)) (hdpp _) (hdmp _)
  refine ⟨?_,Sp,Sm,hsp.2.1,?_,?_,?_,?_,?_,hsp.2.2.2.1,hsm.2.2.2.1,
    hsp.2.2.2.2.1,hsm.2.2.2.2.1⟩
  · intro r hr
    have heta : 0 ≤ eta (φ n) := by dsimp only [eta] <;> positivity
    constructor
    · have hz := spectralTurningRoot_data 1 (b (φ n)) (eta (φ n)) (omega (φ n)) heta
      exact ((homogeneousSpectralLocalizationFrequency_strictMono 1 (b (φ n)) (eta (φ n))
        (omega (φ n)) heta).monotoneOn hr.1 hz.1 (hr.2.trans hRp)).trans_eq hz.2
    · have hz := spectralTurningRoot_data (-1) (b (φ n)) (eta (φ n)) (omega (φ n)) heta
      exact ((homogeneousSpectralLocalizationFrequency_strictMono (-1) (b (φ n)) (eta (φ n))
        (omega (φ n)) heta).monotoneOn hr.1 hz.1 (hr.2.trans hRm)).trans_eq hz.2
  · simpa only [Complex.ofReal_neg] using hsm.2.1
  · simpa only [Complex.ofReal_one,one_mul] using hsp.2.2.1
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using hsm.2.2.1
  · intro r _
    rw [hsp.1]
    exact hfloor.1.trans (spectralTurning_weight_floor _ _ _ _ _ _ _)
  · intro r _
    rw [hsm.1]
    exact hfloor.2.trans (spectralTurning_weight_floor _ _ _ _ _ _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledInwardBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small two-channel Robin error preserves a strictly negative real
boundary form. The estimate permits either channel value to vanish. -/

namespace DefocusingNLS

private theorem real_boundary_bound (x y b : ℂ) :
    (star x*y).re ≤ b.re*‖x‖^2+‖x‖*‖y-b*x‖ := by
  have he : (star x*(b*x)).re = b.re*‖x‖^2 := by
    rw [Complex.sq_norm]
    simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.normSq_apply]
    ring
  have hr : star x*y = star x*(b*x)+star x*(y-b*x) := by ring
  rw [hr,Complex.add_re,he]
  exact add_le_add le_rfl ((Complex.re_le_norm (star x*(y-b*x))).trans_eq (by rw [norm_mul,norm_star]))

private theorem max_product_bound (x y : ℝ) :
    (x+y)*max x y ≤ 2*(x^2+y^2) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem spectralCoupled_inward_boundary {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E)
    (c eps : ℝ) (heps : 0 ≤ eps) (hsmall : eps ≤ c/4)
    (q : (ℂ × ℂ) × (ℂ × ℂ))
    (hp : ((Sp.U R).2/(Sp.U R).1).re ≤ -c*(Sp.k R)^2)
    (hm : ((Sm.U R).2/(Sm.U R).1).re ≤ -c*(Sm.k R)^2)
    (herr : spectralShellPairNorm (Sp.k R) (Sm.k R)
      (q-(Sp.extension q.1.1 R,Sm.extension q.2.1 R)) ≤
      eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) :
    (star q.1.1*q.1.2).re+(star q.2.1*q.2.2).re ≤
      -(c/2)*((Sp.k R*‖q.1.1‖)^2+(Sm.k R*‖q.2.1‖)^2) := by
  let x := Sp.k R*‖q.1.1‖
  let y := Sm.k R*‖q.2.1‖
  let M := max x y
  have hep : spectralShellNorm (Sp.k R) (q.1-Sp.extension q.1.1 R) ≤ eps*M :=
    (le_max_left _ _).trans herr
  have hem : spectralShellNorm (Sm.k R) (q.2-Sm.extension q.2.1 R) ≤ eps*M :=
    (le_max_right _ _).trans herr
  have hbp := Sp.inner_slope_bound hRE q.1 (eps*M) hep
  have hbm := Sm.inner_slope_bound hRE q.2 (eps*M) hem
  have hb1 := real_boundary_bound q.1.1 q.1.2 ((Sp.U R).2/(Sp.U R).1)
  have hb2 := real_boundary_bound q.2.1 q.2.2 ((Sm.U R).2/(Sm.U R).1)
  have h1 : (star q.1.1*q.1.2).re ≤ -c*x^2+eps*x*M := by
    calc
      _ ≤ _ := hb1
      _ ≤ (-c*(Sp.k R)^2)*‖q.1.1‖^2+‖q.1.1‖*(Sp.k R*(eps*M)) :=
        add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hbp (norm_nonneg _))
      _ = _ := by dsimp only [x] <;> ring
  have h2 : (star q.2.1*q.2.2).re ≤ -c*y^2+eps*y*M := by
    calc
      _ ≤ _ := hb2
      _ ≤ (-c*(Sm.k R)^2)*‖q.2.1‖^2+‖q.2.1‖*(Sm.k R*(eps*M)) :=
        add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hbm (norm_nonneg _))
      _ = _ := by dsimp only [y] <;> ring
  have hmax := mul_le_mul_of_nonneg_left (max_product_bound x y) heps
  change eps*((x+y)*M) ≤ eps*(2*(x^2+y^2)) at hmax
  have hcoeff := mul_le_mul_of_nonneg_right hsmall (add_nonneg (sq_nonneg x) (sq_nonneg y))
  change _ ≤ -(c/2)*(x^2+y^2)
  nlinarith [sq_nonneg x,sq_nonneg y]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoupledBoundaryZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonnegative interior momentum and the inward outgoing boundary form
force the entire two-channel Cauchy state to vanish. -/

namespace DefocusingNLS

theorem spectralCoupled_boundary_zero {R E A : ℝ}
    (Sp Sm : SpectralScalarBoundarySystem R E A) (hRE : R ≤ E)
    (c eps : ℝ) (hc : 0 < c) (heps : 0 ≤ eps) (hsmall : eps ≤ c/4)
    (q : (ℂ × ℂ) × (ℂ × ℂ))
    (hp : ((Sp.U R).2/(Sp.U R).1).re ≤ -c*(Sp.k R)^2)
    (hm : ((Sm.U R).2/(Sm.U R).1).re ≤ -c*(Sm.k R)^2)
    (herr : spectralShellPairNorm (Sp.k R) (Sm.k R)
      (q-(Sp.extension q.1.1 R,Sm.extension q.2.1 R)) ≤
      eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖))
    (hflux : 0 ≤ (star q.1.1*q.1.2).re+(star q.2.1*q.2.2).re) : q = 0 := by
  have hb := spectralCoupled_inward_boundary Sp Sm hRE c eps heps hsmall q hp hm herr
  have hkp := Sp.positive_k R ⟨le_rfl,hRE⟩
  have hkm := Sm.positive_k R ⟨le_rfl,hRE⟩
  have hs : (Sp.k R*‖q.1.1‖)^2+(Sm.k R*‖q.2.1‖)^2 = 0 := by
    have hn := add_nonneg (sq_nonneg (Sp.k R*‖q.1.1‖)) (sq_nonneg (Sm.k R*‖q.2.1‖))
    nlinarith
  have hvp : q.1.1 = 0 := by
    have he : Sp.k R*‖q.1.1‖ = 0 := by nlinarith [sq_nonneg (Sm.k R*‖q.2.1‖)]
    exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hkp.ne')
  have hvm : q.2.1 = 0 := by
    have he : Sm.k R*‖q.2.1‖ = 0 := by nlinarith [sq_nonneg (Sp.k R*‖q.1.1‖)]
    exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hkm.ne')
  have hsp := Sp.inner_slope_bound hRE q.1
    (eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) ((le_max_left _ _).trans herr)
  have hsm := Sm.inner_slope_bound hRE q.2
    (eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) ((le_max_right _ _).trans herr)
  simp only [hvp,hvm,norm_zero,mul_zero,max_self,sub_zero] at hsp hsm
  exact Prod.ext (Prod.ext hvp (norm_eq_zero.mp (le_antisymm hsp (norm_nonneg _))))
    (Prod.ext hvm (norm_eq_zero.mp (le_antisymm hsm (norm_nonneg _))))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform logarithmic symbols on escaping half-lines. Constants are shared
by the parameter sequence, while each fixed derivative order can discard a
finite initial segment. This is the quantifier order needed at the remote
endpoint. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

namespace HasUniformLogJetBound
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : ℕ → ℝ} {sigma tau : ℝ} {f g : ℕ → ℝ → A}

theorem mono (hf : HasUniformLogJetBound L sigma f) (hL : Tendsto L atTop atTop)
    (hst : sigma ≤ tau) : HasUniformLogJetBound L tau f := by
  refine ⟨hf.smooth,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hL.eventually (eventually_ge_atTop (0 : ℝ))] with n hn hLn
  intro t ht
  exact (hn t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (hLn.trans ht.le))) hC)

theorem eventually_small (hf : HasUniformLogJetBound L sigma f)
    (hL : Tendsto L atTop atTop) (hsigma : sigma < 0) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖f n t‖ < eps := by
  obtain ⟨C,hC,hb⟩ := hf.bound 0
  have he : Tendsto (fun n => C*Real.exp (sigma*L n)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hsigma).2 hL)
    simpa only [mul_zero,Function.comp_def] using hh.const_mul C
  filter_upwards [hb,he.eventually (gt_mem_nhds heps)] with n hn hsmall
  intro t ht
  have ht' : ‖f n t‖ ≤ C*Real.exp (sigma*L n) := by
    simpa only [iteratedDeriv_zero] using (hn t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht.le hsigma.le)) hC)
  exact ht'.trans_lt hsmall

theorem deriv (hf : HasUniformLogJetBound L sigma f) :
    HasUniformLogJetBound L sigma (fun n => deriv (f n)) := by
  refine ⟨hf.smooth.mono (fun _ hn => hn.deriv_of_isOpen isOpen_Ioi (by simp)),?_⟩
  intro k
  simpa only [← iteratedDeriv_succ'] using hf.bound (k+1)

theorem add (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L sigma g) :
    HasUniformLogJetBound L sigma (fun n t => f n t+g n t) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with n hfn hgn
    exact hfn.add hgn
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    obtain ⟨D,hD,hd⟩ := hg.bound k
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    filter_upwards [hb,hd,hf.smooth,hg.smooth] with n hn hn' hfn hgn
    intro t ht
    have hft := (hfn t ht).contDiffAt (Ioi_mem_nhds ht)
    have hgt := (hgn t ht).contDiffAt (Ioi_mem_nhds ht)
    rw [iteratedDeriv_fun_add (hft.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hgt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    exact (norm_add_le _ _).trans ((add_le_add (hn t ht) (hn' t ht)).trans_eq (by ring))

theorem neg (hf : HasUniformLogJetBound L sigma f) :
    HasUniformLogJetBound L sigma (fun n t => -f n t) := by
  refine ⟨hf.smooth.mono (fun _ hn => hn.neg),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  exact ⟨C,hC,by simpa only [iteratedDeriv_fun_neg,norm_neg] using hb⟩

theorem sub (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L sigma g) :
    HasUniformLogJetBound L sigma (fun n t => f n t-g n t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolProduct
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Products and linear maps preserve the uniform symbol bounds needed by
the finite remote block reduction. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {L : ℕ → ℝ}

theorem of_single {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {sigma : ℝ} {f : ℝ → A} (hf : HasLogJetBound sigma f)
    (hL : Tendsto L atTop atTop) : HasUniformLogJetBound L sigma (fun _ => f) := by
  obtain ⟨T,hT⟩ := hf.smooth
  refine ⟨?_,?_⟩
  · filter_upwards [hL.eventually (eventually_ge_atTop T)] with n hn
    exact hT.mono (Ioi_subset_Ioi hn)
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    obtain ⟨S,hS⟩ := eventually_atTop.mp hb
    refine ⟨C,hC,?_⟩
    filter_upwards [hL.eventually (eventually_ge_atTop S)] with n hn
    intro t ht
    exact hS t (hn.trans ht.le)

theorem eventually_congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {sigma : ℝ} {f g : ℕ → ℝ → A} (hf : HasUniformLogJetBound L sigma f)
    (hfg : ∀ᶠ n in atTop, EqOn (f n) (g n) (Ioi (L n))) :
    HasUniformLogJetBound L sigma g := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hfg] with n hn he
    exact hn.congr (fun t ht => (he ht).symm)
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,hfg] with n hn he
    intro t ht
    rw [← he.iteratedDeriv_of_isOpen isOpen_Ioi k ht]
    exact hn t ht

theorem map {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {sigma : ℝ} {f : ℕ → ℝ → A}
    (hf : HasUniformLogJetBound L sigma f) (T : A →L[ℝ] B) :
    HasUniformLogJetBound L sigma (fun n t => T (f n t)) := by
  refine ⟨hf.smooth.mono (fun _ hn => T.contDiff.comp_contDiffOn hn),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  refine ⟨‖T‖*C,by positivity,?_⟩
  filter_upwards [hb,hf.smooth] with n hn hs
  intro t ht
  have hft := (hs t ht).contDiffAt (Ioi_mem_nhds ht)
  have hh := T.norm_iteratedFDeriv_comp_left hft (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Function.comp_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hn t ht) (norm_nonneg _)).trans_eq (by ring))

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {sigma tau : ℝ} {f g : ℕ → ℝ → R}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => f n t*g n t) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with n hn hn'
    exact hn.mul hn'
  · intro k
    choose C hC hb using hf.bound
    choose D hD hd using hg.bound
    let A := ∑ i ∈ Finset.range (k+1), ‖(k.choose i : R)‖*C i*D (k-i)
    have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (hC i)) (hD (k-i)))
    refine ⟨A,hA,?_⟩
    have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (f n) t‖ ≤ C i*Real.exp (sigma*t) :=
      (eventually_all_finset _).mpr (fun i _ => hb i)
    have hgb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv (k-i) (g n) t‖ ≤ D (k-i)*Real.exp (tau*t) :=
      (eventually_all_finset _).mpr (fun i _ => hd (k-i))
    filter_upwards [hfb,hgb,hf.smooth,hg.smooth] with n hn hn' hfn hgn
    intro t ht
    rw [iteratedDeriv_fun_mul
      (((hfn t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (((hgn t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1),
          (‖(k.choose i : R)‖*C i*D (k-i))*Real.exp ((sigma+tau)*t) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul (hn i hi t ht) (hn' i hi t ht) (norm_nonneg _)
            (mul_nonneg (hC i) (Real.exp_pos _).le)) (norm_nonneg (k.choose i : R))
        apply ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        convert hh using 1
        · ring
        · rw [add_mul,Real.exp_add]
          ring
      _ = A*Real.exp ((sigma+tau)*t) := by rw [← Finset.sum_mul]

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolBilinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbol bounds for the varying Sylvester operator. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {L : ℕ → ℝ}

theorem const {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : A) : HasUniformLogJetBound L 0 (fun _ _ => c) := by
  refine ⟨Eventually.of_forall (fun _ => contDiffOn_const),?_⟩
  intro k
  refine ⟨‖c‖,norm_nonneg _,Eventually.of_forall (fun _ t _ => ?_)⟩
  by_cases hk : k = 0
  · subst k; simp
  · simp [iteratedDeriv_const,hk]

theorem zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (sigma : ℝ) :
    HasUniformLogJetBound L sigma (fun _ _ => (0 : A)) := by
  refine ⟨Eventually.of_forall (fun _ => contDiffOn_const),?_⟩
  intro k
  exact ⟨0,le_rfl,Eventually.of_forall (fun _ t _ => by simp)⟩

theorem norm_jet_within {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : ℝ → D) {b t : ℝ} (hs : ContDiffOn ℝ ∞ v (Ioi b)) (ht : t ∈ Ioi b) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i v (Ioi b) t‖ = ‖iteratedDeriv i v t‖ := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn
    (((hs t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

theorem bilinear {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {sigma tau : ℝ} {f : ℕ → ℝ → A} {g : ℕ → ℝ → B}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g)
    (T : A →L[ℝ] B →L[ℝ] C) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => T (f n t) (g n t)) := by
  have hsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun t => T (f n t) (g n t)) (Ioi (L n)) := by
    filter_upwards [hf.smooth,hg.smooth] with n hn hn'
    exact T.isBoundedBilinearMap.contDiff.comp_contDiffOn (hn.prodMk hn')
  refine ⟨hsm,?_⟩
  intro k
  choose U hU hu using hf.bound
  choose V hV hv using hg.bound
  let K := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*U i*V (k-i)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hU i)) (hV (k-i)))
  refine ⟨‖T‖*K,mul_nonneg (norm_nonneg T) hK,?_⟩
  have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedDeriv i (f n) t‖ ≤ U i*Real.exp (sigma*t) :=
    (eventually_all_finset _).mpr (fun i _ => hu i)
  have hgb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedDeriv (k-i) (g n) t‖ ≤ V (k-i)*Real.exp (tau*t) :=
    (eventually_all_finset _).mpr (fun i _ => hv (k-i))
  filter_upwards [hfb,hgb,hf.smooth,hg.smooth,hsm] with n hn hn' hfn hgn htn
  intro t ht
  have hh := T.norm_iteratedFDerivWithin_le_of_bilinear hfn hgn
    isOpen_Ioi.uniqueDiffOn ht (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  rw [norm_jet_within _ htn ht k] at hh
  simp_rw [norm_jet_within _ hfn ht,norm_jet_within _ hgn ht] at hh
  apply hh.trans
  calc
    _ ≤ ‖T‖ * ∑ i ∈ Finset.range (k+1),
        ((k.choose i : ℝ)*U i*V (k-i))*Real.exp ((sigma+tau)*t) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
      apply Finset.sum_le_sum
      intro i hi
      have hb := mul_le_mul_of_nonneg_left
        (mul_le_mul (hn i hi t ht) (hn' i hi t ht) (norm_nonneg _)
          (mul_nonneg (hU i) (Real.exp_pos _).le)) (Nat.cast_nonneg (k.choose i) : (0 : ℝ) ≤ _)
      convert hb using 1 <;> first | (with_reducible_and_instances rfl) | ((try rw [add_mul,Real.exp_add]) <;> ring)
    _ = (‖T‖*K)*Real.exp ((sigma+tau)*t) := by rw [← Finset.sum_mul]; ring

theorem apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {sigma tau : ℝ} {f : ℕ → ℝ → (A →L[ℝ] B)} {g : ℕ → ℝ → A}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => f n t (g n t)) := by
  exact hf.bilinear hg (ContinuousLinearMap.id ℝ (A →L[ℝ] B))

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One exact near-identity reduction step for the four remote coordinates.
The commutator cancels the off-block coefficient before any norm estimate. -/

namespace DefocusingNLS

theorem spectralRemote_near_identity_inverse (S : SpectralRemoteOperator) (hS : ‖S‖ ≤ 1/2) :
    IsUnit (1+S) ∧ ‖Ring.inverse (1+S)‖ ≤ 2 := by
  have hsmall : ‖-S‖ < 1 := by rw [norm_neg]; linarith
  have hunit : IsUnit (1+S) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hsmall
  have hmul := Ring.inverse_mul_cancel (1+S) hunit
  have hid : Ring.inverse (1+S) = 1-Ring.inverse (1+S)*S := by
    rw [mul_add,mul_one] at hmul
    exact eq_sub_of_add_eq hmul
  have hn : ‖Ring.inverse (1+S)‖ ≤ 1+‖Ring.inverse (1+S)‖*‖S‖ := by
    calc
      _ = ‖1-Ring.inverse (1+S)*S‖ := congrArg norm hid
      _ ≤ ‖(1 : SpectralRemoteOperator)‖+‖Ring.inverse (1+S)*S‖ := norm_sub_le _ _
      _ ≤ 1+‖Ring.inverse (1+S)‖*‖S‖ := by
        rw [norm_one]
        exact add_le_add le_rfl (norm_mul_le (Ring.inverse (1+S)) S)
  have hp := mul_le_mul_of_nonneg_left hS (norm_nonneg (Ring.inverse (1+S)))
  exact ⟨hunit,by linarith⟩

theorem spectralRemote_reduction_identity (L B B₀ S dS : SpectralRemoteOperator)
    (hunit : IsUnit (1+S)) (hcomm : L*S-S*L = B₀-B) :
    spectralRemoteReducedRemainder L B B₀ S dS =
      Ring.inverse (1+S)*(B*S-S*B₀-dS) := by
  have he : (L+B)*(1+S)-dS = (1+S)*(L+B₀)+(B*S-S*B₀-dS) := by
    simp only [add_mul,mul_add,one_mul,mul_one]
    rw [eq_add_of_sub_eq hcomm]
    abel
  rw [spectralRemoteReducedRemainder,he,mul_add,Ring.inverse_mul_cancel_left _ _ hunit]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInverseJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-order bounds for inversion of the remote changes of variables.
The same constant works for every path whose jets obey the stated bounds. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemoteInverseMap_smooth :
    ContDiffOn ℝ ∞ spectralRemoteInverseMap (Metric.ball 0 1) := by
  intro S hS
  have hs : ‖S‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hS
  have hneg : ‖-S‖ < 1 := by simpa only [norm_neg] using hs
  have hu : IsUnit (1+S) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : SpectralRemoteOperator → SpectralRemoteOperator) (1+S) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  exact (hi.comp S (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt

theorem spectralRemote_inverse_jet_bound (N : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set ℝ), IsOpen s →
      ∀ f : ℝ → SpectralRemoteOperator, ContDiffOn ℝ ∞ f s →
      (∀ t ∈ s, ‖f t‖ ≤ 1/2) →
      ∀ t ∈ s, (∀ i : ℕ, i ≤ N → ‖iteratedDeriv i f t‖ ≤ B) →
      ∀ n : ℕ, n ≤ N →
        ‖iteratedDeriv n (fun r => Ring.inverse (1+f r)) t‖ ≤ C := by
  let O : Set SpectralRemoteOperator := Metric.ball 0 1
  let K : Set SpectralRemoteOperator := Metric.closedBall 0 (1/2)
  have hKO : K ⊆ O := by
    intro x hx
    change dist x 0 < 1
    change dist x 0 ≤ 1/2 at hx
    linarith
  have hO : IsOpen O := Metric.isOpen_ball
  have hg := spectralRemoteInverseMap_smooth
  let M : SpectralRemoteOperator → ℝ := fun x => ∑ i ∈ Finset.range (N+1),
    ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O x‖
  have hMc : ContinuousOn M O := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hg.continuousOn_iteratedFDerivWithin (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hO.uniqueDiffOn).norm
  obtain ⟨C₀,hC₀⟩ := (isCompact_closedBall (0 : SpectralRemoteOperator) (1/2)).exists_bound_of_continuousOn (hMc.mono hKO)
  let A := max C₀ 0
  let D := max B 1
  let C := ∑ n ∈ Finset.range (N+1), (n.factorial : ℝ)*A*D^n
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨C,by dsimp only [C] <;> positivity,?_⟩
  intro s hs f hf hsmall t ht hjets n hn
  have hft : f t ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hsmall t ht
  have hmap : MapsTo f s O := fun r hr => hKO (by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hsmall r hr)
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O (f t)‖ ≤ A := by
    have hb : ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O (f t)‖ ≤ M (f t) :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j spectralRemoteInverseMap O (f t)‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))
    exact hb.trans ((le_abs_self _).trans ((hC₀ (f t) hft).trans (le_max_left _ _)))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s t‖ ≤ D^i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      (((hf t ht).contDiffAt (hs.mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ht,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hjets i (hin.trans hn)).trans ((le_max_left B 1).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  have hc := norm_iteratedFDerivWithin_comp_le hg hf (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
    hO.uniqueDiffOn hs.uniqueDiffOn hmap ht houter hinner
  have hcomp : ContDiffAt ℝ n (spectralRemoteInverseMap ∘ f) t :=
    (((hg.comp hf hmap) t ht).contDiffAt (hs.mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hcomp ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hc
  apply hc.trans
  exact Finset.single_le_sum (f := fun j => (j.factorial : ℝ)*A*D^j) (fun j _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inversion of a decaying near-identity change preserves uniform symbol
bounds. Consequently an exact block cancellation improves every fixed jet
by the same two powers. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_uniform_inverse {L : ℕ → ℝ} {sigma : ℝ}
    {S : ℕ → ℝ → SpectralRemoteOperator} (hL : Tendsto L atTop atTop)
    (hsigma : sigma < 0) (hS : HasUniformLogJetBound L sigma S) :
    HasUniformLogJetBound L 0 (fun n t => Ring.inverse (1+S n t)) := by
  have hsmall := hS.eventually_small hL hsigma (1/2) (by norm_num)
  have hS0 := hS.mono hL hsigma.le
  have hsm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖S n t‖ ≤ 1/2 :=
    hsmall.mono (fun _ hn t ht => (hn t ht).le)
  refine ⟨?_,?_⟩
  · filter_upwards [hS.smooth,hsmall] with n hn hsn
    exact spectralRemoteInverseMap_smooth.comp hn (by
      intro t ht
      change dist (S n t) 0 < 1
      rw [dist_zero_right]
      exact (hsn t ht).trans (by norm_num))
  · intro k
    choose C hC hb using hS0.bound
    let B := ∑ i ∈ Finset.range (k+1), C i
    obtain ⟨D,hD,hd⟩ := spectralRemote_inverse_jet_bound k B
    refine ⟨D,hD,?_⟩
    have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (S n) t‖ ≤ C i := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using
        ((eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hb i))
    filter_upwards [hfb,hS.smooth,hsm] with n hn hsn hsmalln
    intro t ht
    have hj (i : ℕ) (hi : i ≤ k) : ‖iteratedDeriv i (S n) t‖ ≤ B :=
      (hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) t ht).trans
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    simpa only [zero_mul,Real.exp_zero,mul_one] using
      hd (Ioi (L n)) isOpen_Ioi (S n) hsn hsmalln t ht hj k le_rfl

theorem spectralRemote_uniform_reduction {L : ℕ → ℝ} {sigma : ℝ}
    (hL : Tendsto L atTop atTop) (hsigma : sigma < 0)
    (Lambda B B₀ S : ℕ → ℝ → SpectralRemoteOperator)
    (hB : HasUniformLogJetBound L 0 B) (hB₀ : HasUniformLogJetBound L 0 B₀)
    (hS : HasUniformLogJetBound L sigma S)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      Lambda n t*S n t-S n t*Lambda n t = B₀ n t-B n t) :
    HasUniformLogJetBound L sigma (fun n t =>
      spectralRemoteReducedRemainder (Lambda n t) (B n t) (B₀ n t) (S n t) (deriv (S n) t)) := by
  have hInv := spectralRemote_uniform_inverse hL hsigma hS
  have hBS : HasUniformLogJetBound L sigma (fun n t => B n t*S n t) := by
    simpa only [zero_add] using hB.mul hS
  have hSB : HasUniformLogJetBound L sigma (fun n t => S n t*B₀ n t) := by
    simpa only [add_zero] using hS.mul hB₀
  have hprod : HasUniformLogJetBound L sigma (fun n t =>
      Ring.inverse (1+S n t)*(B n t*S n t-S n t*B₀ n t-deriv (S n) t)) := by
    simpa only [zero_add] using hInv.mul ((hBS.sub hSB).sub hS.deriv)
  apply hprod.eventually_congr
  filter_upwards [hcomm,hS.eventually_small hL hsigma (1/2) (by norm_num)] with n hn hsn
  intro t ht
  exact (spectralRemote_reduction_identity _ _ _ _ _
    (spectralRemote_near_identity_inverse (S n t) (hsn t ht).le).1 (hn t ht)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFiniteReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite remote block reduction. Every iteration gains two powers, with
uniform bounds for all fixed logarithmic derivatives. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_finite_reduction
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X)
    (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    let d := spectralRemoteReductionData Lambda B P K m
    HasUniformLogJetBound L 0 d.1 ∧
      HasUniformLogJetBound L (-2*(m : ℝ)) d.2 ∧
      (∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), P (d.1 n t) = d.1 n t) := by
  induction m with
  | zero =>
      refine ⟨HasUniformLogJetBound.zero 0,?_,?_⟩
      · simpa [spectralRemoteReductionData] using hB
      · exact Eventually.of_forall (fun _ _ _ => map_zero P)
  | succ m ih =>
      obtain ⟨hA,hR,hblock⟩ := ih
      let A := (spectralRemoteReductionData Lambda B P K m).1
      let R := (spectralRemoteReductionData Lambda B P K m).2
      let S := fun n t => K n t (R n t)
      let A' := fun n t => A n t+P (R n t)
      let B' := fun n t => A n t+R n t
      let R' := fun n t => spectralRemoteReducedRemainder
        (Lambda n t) (B' n t) (A' n t) (S n t) (deriv (S n) t)
      change HasUniformLogJetBound L 0 A' ∧
        HasUniformLogJetBound L (-2*(↑(m+1))) R' ∧ _
      have hneg : (-2 : ℝ)+(-2*(m : ℝ)) < 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hS : HasUniformLogJetBound L (-2+(-2*(m : ℝ))) S := hK.apply hR
      have hR0 := hR.mono hL (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : -2*(m : ℝ) ≤ 0)
      have hA' : HasUniformLogJetBound L 0 A' := hA.add (hR0.map P)
      have hB' : HasUniformLogJetBound L 0 B' := hA.add hR0
      have hc : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
          Lambda n t*S n t-S n t*Lambda n t = A' n t-B' n t := by
        filter_upwards [hcomm] with n hn
        intro t ht
        dsimp only [S,A',B']
        rw [hn t ht]
        abel
      refine ⟨hA',?_,?_⟩
      · have he : (-2 : ℝ)+(-2*(m : ℝ)) = -2*((m+1 : ℕ) : ℝ) := by
          push_cast <;> ring
        rw [← he]
        exact spectralRemote_uniform_reduction hL hneg Lambda B' A' S hB' hA' hS hc
      · filter_upwards [hblock] with n hn
        intro t ht
        change P (A n t+P (R n t)) = A n t+P (R n t)
        rw [map_add,hP,hn t ht]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite product of the remote near-identity changes. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_reduction_change_symbol
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    HasUniformLogJetBound L (-2*((m+1 : ℕ) : ℝ))
      (spectralRemoteReductionChange Lambda B P K m) := by
  have hr := (spectralRemote_finite_reduction hL Lambda B P K hP hB hK hcomm m).2.1
  have hs := hK.apply hr
  have he : (-2 : ℝ)+(-2*(m : ℝ)) = -2*((m+1 : ℕ) : ℝ) := by push_cast <;> ring
  unfold spectralRemoteReductionChange
  rw [← he]
  exact hs

theorem spectralRemote_reduction_frame_symbol
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    HasUniformLogJetBound L (-2)
      (fun n t => spectralRemoteReductionFrame Lambda B P K m n t-1) := by
  induction m with
  | zero => simpa [spectralRemoteReductionFrame] using
      (HasUniformLogJetBound.zero (L := L) (-2) :
        HasUniformLogJetBound L (-2) (fun _ _ => (0 : SpectralRemoteOperator)))
  | succ m ih =>
      have hs := (spectralRemote_reduction_change_symbol hL Lambda B P K hP hB hK hcomm m).mono hL
        (show -2*((m+1 : ℕ) : ℝ) ≤ -2 by push_cast <;> nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have ht : HasUniformLogJetBound L 0 (spectralRemoteReductionFrame Lambda B P K m) := by
        have hh := (HasUniformLogJetBound.const (L := L) (1 : SpectralRemoteOperator)).add
          (ih.mono hL (by norm_num))
        convert hh using 1
        all_goals try with_reducible_and_instances rfl
        funext n t
        abel
      have hp : HasUniformLogJetBound L (-2) (fun n t =>
          spectralRemoteReductionFrame Lambda B P K m n t*
            spectralRemoteReductionChange Lambda B P K m n t) := by
        simpa only [zero_add] using ht.mul hs
      have hh : HasUniformLogJetBound L (-2) (fun n t =>
          (spectralRemoteReductionFrame Lambda B P K m n t-1)+
            spectralRemoteReductionFrame Lambda B P K m n t*
              spectralRemoteReductionChange Lambda B P K m n t) := by
        exact ih.add hp
      convert hh using 1
      all_goals try with_reducible_and_instances rfl
      funext n t
      simp only [spectralRemoteReductionFrame,mul_add,mul_one]
      abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFrameEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact intertwining of the original and finitely reduced equations. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_reduction_conjugacy (Lambda B A S dS : SpectralRemoteOperator)
    (hu : IsUnit (1+S)) :
    (1+S)*(Lambda+A+spectralRemoteReducedRemainder Lambda B A S dS) =
      (Lambda+B)*(1+S)-dS := by
  have he : Lambda+A+spectralRemoteReducedRemainder Lambda B A S dS =
      Ring.inverse (1+S)*((Lambda+B)*(1+S)-dS) := by
    unfold spectralRemoteReducedRemainder
    abel
  rw [he,Ring.mul_inverse_cancel_left _ _ hu]

theorem spectralRemote_frame_step
    (T S : ℝ → SpectralRemoteOperator) (t : ℝ)
    (M N N' dS : SpectralRemoteOperator)
    (hT : HasDerivAt T (M*T t-T t*N) t)
    (hS : HasDerivAt S dS t)
    (hc : (1+S t)*N' = N*(1+S t)-dS) :
    HasDerivAt (fun r => T r*(1+S r))
      (M*(T t*(1+S t))-(T t*(1+S t))*N') t := by
  apply (hT.mul (hS.const_add 1)).congr_deriv
  calc
    _ = M*(T t*(1+S t))-T t*(N*(1+S t)-dS) := by
      simp only [sub_mul,mul_sub,mul_add,mul_one,mul_assoc]
      abel
    _ = _ := by rw [← hc,mul_assoc]

theorem spectralRemote_reduction_data_step
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (m n : ℕ) (t : ℝ)
    (hu : IsUnit (1+spectralRemoteReductionChange Lambda B P K m n t)) :
    let S := spectralRemoteReductionChange Lambda B P K m
    let d := spectralRemoteReductionData Lambda B P K m
    let d' := spectralRemoteReductionData Lambda B P K (m+1)
    (1+S n t)*(Lambda n t+d'.1 n t+d'.2 n t) =
      (Lambda n t+d.1 n t+d.2 n t)*(1+S n t)-deriv (S n) t := by
  dsimp only
  have he := spectralRemote_reduction_conjugacy (Lambda n t)
    ((spectralRemoteReductionData Lambda B P K m).1 n t+
      (spectralRemoteReductionData Lambda B P K m).2 n t)
    ((spectralRemoteReductionData Lambda B P K m).1 n t+
      P ((spectralRemoteReductionData Lambda B P K m).2 n t))
    (spectralRemoteReductionChange Lambda B P K m n t)
    (deriv (spectralRemoteReductionChange Lambda B P K m n) t) hu
  have hf : spectralRemoteReductionChange Lambda B P K m n =
      (fun t => K n t ((spectralRemoteReductionData Lambda B P K m).2 n t)) := by
    funext t
    rfl
  rw [hf] at he ⊢
  simpa only [spectralRemoteReductionData,spectralRemoteReductionChange,add_assoc] using he

theorem spectralRemote_reduction_frame_equation
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      let T := spectralRemoteReductionFrame Lambda B P K m
      let d := spectralRemoteReductionData Lambda B P K m
      HasDerivAt (T n)
        ((Lambda n t+B n t)*T n t-T n t*(Lambda n t+d.1 n t+d.2 n t)) t := by
  induction m with
  | zero =>
      apply Eventually.of_forall
      intro n t ht
      simpa only [spectralRemoteReductionFrame,spectralRemoteReductionData,mul_one,one_mul,
        add_zero,sub_self] using (hasDerivAt_const t (1 : SpectralRemoteOperator))
  | succ m ih =>
      let T := spectralRemoteReductionFrame Lambda B P K m
      let S := spectralRemoteReductionChange Lambda B P K m
      let d := spectralRemoteReductionData Lambda B P K m
      have hs := spectralRemote_reduction_change_symbol hL Lambda B P K hP hB hK hcomm m
      have hneg : -2*((m+1 : ℕ) : ℝ) < 0 := by
        push_cast <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
      filter_upwards [ih,hs.smooth,hs.eventually_small hL hneg (1/2) (by norm_num)] with n hn hsn hsmall
      intro t ht
      have hdS : HasDerivAt (S n) (deriv (S n) t) t :=
        ((hsn t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have he := spectralRemote_reduction_data_step Lambda B P K m n t
        (spectralRemote_near_identity_inverse (S n t) (hsmall t ht).le).1
      exact spectralRemote_frame_step (T n) (S n) t (Lambda n t+B n t)
        (Lambda n t+d.1 n t+d.2 n t)
        (Lambda n t+(spectralRemoteReductionData Lambda B P K (m+1)).1 n t+
          (spectralRemoteReductionData Lambda B P K (m+1)).2 n t)
        (deriv (S n) t) (hn t ht) hdS he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFrameInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform invertibility of the constructed finite change of variables. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_reduction_frame_inverse
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      IsUnit (spectralRemoteReductionFrame Lambda B P K m n t) ∧
      ‖spectralRemoteReductionFrame Lambda B P K m n t‖ ≤ 2 ∧
      ‖Ring.inverse (spectralRemoteReductionFrame Lambda B P K m n t)‖ ≤ 2 := by
  have hs := spectralRemote_reduction_frame_symbol hL Lambda B P K hP hB hK hcomm m
  filter_upwards [hs.eventually_small hL (by norm_num) (1/2) (by norm_num)] with n hn
  intro t ht
  let T := spectralRemoteReductionFrame Lambda B P K m n t
  have hh : ‖T-1‖ ≤ 1/2 := (hn t ht).le
  have he : (1 : SpectralRemoteOperator)+(T-1) = T := by abel
  have hi := spectralRemote_near_identity_inverse (T-1) hh
  rw [he] at hi
  refine ⟨hi.1,?_,hi.2⟩
  calc
    ‖T‖ = ‖(1 : SpectralRemoteOperator)+(T-1)‖ := by rw [he]
    _ ≤ ‖(1 : SpectralRemoteOperator)‖+‖T-1‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

theorem spectralRemote_reduction_frame_inverse_symbol
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    HasUniformLogJetBound L 0
      (fun n t => Ring.inverse (spectralRemoteReductionFrame Lambda B P K m n t)) := by
  have hs := spectralRemote_reduction_frame_symbol hL Lambda B P K hP hB hK hcomm m
  have hi := spectralRemote_uniform_inverse hL (by norm_num) hs
  have he (n : ℕ) (t : ℝ) : (1 : SpectralRemoteOperator)+
      (spectralRemoteReductionFrame Lambda B P K m n t-1) =
      spectralRemoteReductionFrame Lambda B P K m n t := by abel
  simpa only [he] using hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The four-coordinate off-block Sylvester equation. The outgoing two-plane
is kept intact, so no separation is required between its two eigenvalues. -/

namespace DefocusingNLS

theorem spectralRemote_sylvester (r : ℝ) (hr : r ≠ 0)
    (lambda : SpectralRemoteIndex → ℂ) (B : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ)
    (hgap : ∀ i j, spectralRemoteBlock i ≠ spectralRemoteBlock j → lambda i ≠ lambda j) :
    Matrix.diagonal (fun i => (r : ℂ)^2*lambda i)*spectralRemoteOffChange r lambda B-
      spectralRemoteOffChange r lambda B*Matrix.diagonal (fun i => (r : ℂ)^2*lambda i) =
        spectralRemoteBlockPart B-B := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hij : spectralRemoteBlock i = spectralRemoteBlock j
  · simp only [spectralRemoteOffChange,spectralRemoteBlockPart,hij,ite_true, if_true,mul_zero,zero_mul,sub_self]
  · have hden : lambda i-lambda j ≠ 0 := sub_ne_zero.mpr (hgap i j hij)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    simp only [spectralRemoteOffChange,spectralRemoteBlockPart,hij,ite_false, if_false,zero_sub]
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform gaps between the outgoing two-plane and each incoming line.
No gap is imposed within the outgoing block. -/

namespace DefocusingNLS

theorem spectralRemote_root_branch_bounds (h c : ℝ) (hh : h^2 = 1) (hc : |c| ≤ 1/32) :
    ‖homogeneousSpectralLocalizationRemoteRoot h 1 c‖ ≤ 1/8 ∧
      3/8 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h (-1) c‖ := by
  have habs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hcl := (abs_le.mp hc).1
  have hcu := (abs_le.mp hc).2
  have hs0 := Real.sqrt_nonneg (1/16-c)
  have hs2 := Real.sq_sqrt (by linarith : 0 ≤ 1/16-c)
  have hslo : 1/8 ≤ Real.sqrt (1/16-c) := by nlinarith
  have hshi : Real.sqrt (1/16-c) ≤ 3/8 := by nlinarith
  simp only [homogeneousSpectralLocalizationRemoteRoot,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_I,habs,one_mul]
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [neg_one_mul,abs_of_nonpos (by linarith)]
    linarith

theorem spectralRemote_root_outgoing_incoming_gap (h k c d : ℝ)
    (hh : h^2 = 1) (hk : k^2 = 1) (hc : |c| ≤ 1/32) (hd : |d| ≤ 1/32) :
    1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h 1 c-
      homogeneousSpectralLocalizationRemoteRoot k (-1) d‖ := by
  have hp := (spectralRemote_root_branch_bounds h c hh hc).1
  have hm := (spectralRemote_root_branch_bounds k d hk hd).2
  have hn := norm_sub_norm_le
    (homogeneousSpectralLocalizationRemoteRoot k (-1) d)
    (homogeneousSpectralLocalizationRemoteRoot h 1 c)
  rw [norm_sub_rev] at hn
  linarith

theorem spectralRemote_root_incoming_gap (c d : ℝ) :
    1/2 ≤ ‖homogeneousSpectralLocalizationRemoteRoot 1 (-1) c-
      homogeneousSpectralLocalizationRemoteRoot (-1) (-1) d‖ := by
  have hs := Real.sqrt_nonneg (1/16-c)
  have ht := Real.sqrt_nonneg (1/16-d)
  have he : homogeneousSpectralLocalizationRemoteRoot 1 (-1) c-
      homogeneousSpectralLocalizationRemoteRoot (-1) (-1) d =
      -Complex.I*((1/2+Real.sqrt (1/16-c)+Real.sqrt (1/16-d) : ℝ) : ℂ) := by
    dsimp only [homogeneousSpectralLocalizationRemoteRoot]
    push_cast
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  linarith

theorem spectralRemote_block_gap (c : Fin 2 → ℝ) (hc : ∀ i, |c i| ≤ 1/32)
    (i j : SpectralRemoteIndex) (hij : spectralRemoteBlock i ≠ spectralRemoteBlock j) :
    1/4 ≤ ‖spectralRemoteDiagonalRoot c i-spectralRemoteDiagonalRoot c j‖ := by
  rcases i with ⟨i,bi⟩
  rcases j with ⟨j,bj⟩
  have hsign (a : Fin 2) : ((if a = 0 then 1 else -1) : ℝ)^2 = 1 := by
    split_ifs <;> norm_num
  by_cases hi : bi = 0
  · by_cases hj : bj = 0
    · simp [spectralRemoteBlock,hi,hj] at hij
    · simpa only [spectralRemoteDiagonalRoot,Prod.fst,Prod.snd,hi,hj,ite_true, if_true,ite_false, if_false] using
        spectralRemote_root_outgoing_incoming_gap _ _ _ _ (hsign i) (hsign j) (hc i) (hc j)
  · by_cases hj : bj = 0
    · have hg := spectralRemote_root_outgoing_incoming_gap _ _ _ _ (hsign j) (hsign i) (hc j) (hc i)
      rw [norm_sub_rev] at hg
      simpa only [spectralRemoteDiagonalRoot,Prod.fst,Prod.snd,hi,hj,ite_true, if_true,ite_false, if_false] using hg
    · have hne : i ≠ j := by
        intro he
        simp [spectralRemoteBlock,hi,hj,he] at hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · have hg := spectralRemote_root_incoming_gap (c 0) (c 1)
        change 1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot 1 (if bi = 0 then 1 else -1) (c 0)-
          homogeneousSpectralLocalizationRemoteRoot (-1) (if bj = 0 then 1 else -1) (c 1)‖
        rw [ite_eq_right hi,ite_eq_right hj]
        linarith
      · have hg := spectralRemote_root_incoming_gap (c 0) (c 1)
        rw [norm_sub_rev] at hg
        change 1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot (-1) (if bi = 0 then 1 else -1) (c 1)-
          homogeneousSpectralLocalizationRemoteRoot 1 (if bj = 0 then 1 else -1) (c 0)‖
        rw [ite_eq_right hi,ite_eq_right hj]
        linarith
      · exact False.elim (hne rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolComposition
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth functions of uniformly bounded remote coefficients have uniform
fixed-order logarithmic derivative bounds. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_uniform_compact_comp
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : ℕ → ℝ} {f : ℕ → ℝ → A} {g : A → B}
    {O C : Set A} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hf : HasUniformLogJetBound L 0 f)
    (hmem : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), f n t ∈ C) :
    HasUniformLogJetBound L 0 (fun n t => g (f n t)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hmem] with n hn hm
    exact hg.comp hn (fun t ht => hCO (hm t ht))
  · intro k
    let M : A → ℝ := fun x => ∑ i ∈ Finset.range (k+1),
      ‖iteratedFDerivWithin ℝ i g O x‖
    have hMc : ContinuousOn M O := by
      apply continuousOn_finsetSum
      intro i hi
      exact (hg.continuousOn_iteratedFDerivWithin (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hO.uniqueDiffOn).norm
    obtain ⟨C₀,hC₀⟩ := hC.exists_bound_of_continuousOn (hMc.mono hCO)
    let V := max C₀ 0
    have hV : 0 ≤ V := le_max_right _ _
    choose U hU hu using hf.bound
    let D := max (∑ i ∈ Finset.range (k+1), U i) 1
    have hD : 1 ≤ D := le_max_right _ _
    refine ⟨(k.factorial : ℝ)*V*D^k,by positivity,?_⟩
    have hb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (f n) t‖ ≤ U i := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using
        ((eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hu i))
    filter_upwards [hb,hf.smooth,hmem] with n hn hfn hm
    intro t ht
    have hmaps : MapsTo (f n) (Ioi (L n)) O := fun r hr => hCO (hm r hr)
    have houter (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i g O (f n t)‖ ≤ V := by
      have hh : ‖iteratedFDerivWithin ℝ i g O (f n t)‖ ≤ M (f n t) :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j g O (f n t)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact hh.trans ((le_abs_self _).trans ((hC₀ _ (hm t ht)).trans (le_max_left _ _)))
    have hinner (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i (f n) (Ioi (L n)) t‖ ≤ D^i := by
      rw [HasUniformLogJetBound.norm_jet_within _ hfn ht]
      have hsum : U i ≤ ∑ j ∈ Finset.range (k+1), U j :=
        Finset.single_le_sum (f := U) (fun j _ => hU j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
      exact (hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) t ht).trans
        (hsum.trans ((le_max_left _ _).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hi)))
    have hc := norm_iteratedFDerivWithin_comp_le hg hfn (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
      hO.uniqueDiffOn isOpen_Ioi.uniqueDiffOn hmaps ht houter hinner
    rw [HasUniformLogJetBound.norm_jet_within _ (hg.comp hfn hmaps) ht] at hc
    simpa only [zero_mul,Real.exp_zero,mul_one,Function.comp_def] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform logarithmic jets of the actual leading roots. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_root_smooth (h j : ℝ) :
    ContDiffOn ℝ ∞ (homogeneousSpectralLocalizationRemoteRoot h j) (Iio (1/16)) := by
  have hs : ContDiffOn ℝ ∞ (fun c : ℝ => Real.sqrt (1/16-c)) (Iio (1/16)) :=
    (contDiffOn_const.sub contDiffOn_id).sqrt (fun c hc => ne_of_gt (sub_pos.mpr hc))
  have hr : ContDiffOn ℝ ∞ (fun c : ℝ => ((-1/4+j*Real.sqrt (1/16-c) : ℝ) : ℂ))
      (Iio (1/16)) := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.add (contDiffOn_const.mul hs))
  exact contDiffOn_const.mul hr

theorem spectralRemote_root_continuous (h j : ℝ) :
    Continuous (homogeneousSpectralLocalizationRemoteRoot h j) := by
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_id).sqrt)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolFinite
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coordinate assemblies preserve uniform logarithmic symbols. -/

open Set Filter Topology
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : ℕ → ℝ} {sigma : ℝ}

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ → A)
    (hf : ∀ i ∈ s, HasUniformLogJetBound L sigma (f i)) :
    HasUniformLogJetBound L sigma (fun n t => ∑ i ∈ s, f i n t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasUniformLogJetBound.zero (L := L) sigma :
      HasUniformLogJetBound L sigma (fun _ _ => (0 : A)))
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℕ → ℝ → ι → A} (hf : ∀ i, HasUniformLogJetBound L sigma (fun n t => f n t i)) :
    HasUniformLogJetBound L sigma f := by
  have hh := HasUniformLogJetBound.sum Finset.univ
    (fun i n t => (ContinuousLinearMap.single ℝ (fun _ : ι => A) i) (f n t i))
    (fun i _ => (hf i).map (ContinuousLinearMap.single ℝ (fun _ : ι => A) i))
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext n t i
  simp only [Finset.sum_apply,ContinuousLinearMap.single_apply]
  simp

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteGapSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The separated root denominators have uniform logarithmic jets. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemoteRootDomain_open : IsOpen spectralRemoteRootDomain := by
  change IsOpen {c : Fin 2 → ℝ | ∀ i, c i < 1/16}
  simpa only [ofPred_forall] using
    (isOpen_iInter_of_finite (fun i : Fin 2 => isOpen_lt (continuous_apply i) continuous_const))

theorem spectralRemote_diagonal_root_smooth (i : SpectralRemoteIndex) :
    ContDiffOn ℝ ∞ (fun c => spectralRemoteDiagonalRoot c i) spectralRemoteRootDomain := by
  apply (spectralRemote_root_smooth (if i.1 = 0 then 1 else -1)
    (if i.2 = 0 then 1 else -1)).comp
      (contDiff_apply ℝ ℝ i.1).contDiffOn
  exact fun c hc => hc i.1

theorem spectralRemote_diagonal_root_continuous (i : SpectralRemoteIndex) :
    Continuous (fun c => spectralRemoteDiagonalRoot c i) :=
  (spectralRemote_root_continuous (if i.1 = 0 then 1 else -1)
    (if i.2 = 0 then 1 else -1)).comp (continuous_apply i.1)

theorem spectralRemote_gap_inverse_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (i j : SpectralRemoteIndex) (hij : spectralRemoteBlock i ≠ spectralRemoteBlock j) :
    HasUniformLogJetBound L 0 (fun n t =>
      (spectralRemoteDiagonalRoot (c n t) i-spectralRemoteDiagonalRoot (c n t) j)⁻¹) := by
  let C : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1/32)
  let O : Set (Fin 2 → ℝ) := spectralRemoteRootDomain ∩
    {x | spectralRemoteDiagonalRoot x i-spectralRemoteDiagonalRoot x j ≠ 0}
  have hO : IsOpen O := spectralRemoteRootDomain_open.inter
    (isOpen_ne_fun ((spectralRemote_diagonal_root_continuous i).sub
      (spectralRemote_diagonal_root_continuous j)) continuous_const)
  have hCO : C ⊆ O := by
    intro x hx
    have hn : ‖x‖ ≤ 1/32 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    have hb (k : Fin 2) : |x k| ≤ 1/32 :=
      (show |x k| ≤ ‖x‖ from norm_le_pi_norm x k).trans hn
    refine ⟨fun k => (le_abs_self _).trans_lt ((hb k).trans_lt (by norm_num)),?_⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
      (spectralRemote_block_gap x hb i j hij))
  have hg : ContDiffOn ℝ ∞ (fun x =>
      (spectralRemoteDiagonalRoot x i-spectralRemoteDiagonalRoot x j)⁻¹) O :=
    (((spectralRemote_diagonal_root_smooth i).mono inter_subset_left).sub
      ((spectralRemote_diagonal_root_smooth j).mono inter_subset_left)).inv (fun _ hx => hx.2)
  apply spectralRemote_uniform_compact_comp hO (isCompact_closedBall 0 (1/32)) hCO hg hc
  filter_upwards [hsmall] with n hn
  intro t ht
  change dist (c n t) 0 ≤ 1/32
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)).mpr
    (fun k => by simpa only [Real.norm_eq_abs] using hn t ht k)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatrixOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact matrix realization of the four remote coordinates. -/

namespace DefocusingNLS

theorem spectralRemoteMatrixOperator_smul (c : ℂ) (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (c • M) = c • spectralRemoteMatrixOperator M :=
  map_smul spectralRemoteMatrixEquiv c M

theorem spectralRemoteMatrixOperator_mul (M N : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (M*N) = spectralRemoteMatrixOperator M*spectralRemoteMatrixOperator N :=
  map_mul spectralRemoteMatrixEquiv M N

theorem spectralRemoteMatrixOperator_sub (M N : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (M-N) = spectralRemoteMatrixOperator M-spectralRemoteMatrixOperator N :=
  map_sub spectralRemoteMatrixEquiv M N

theorem spectralRemoteMatrixOperator_inverse (A : SpectralRemoteOperator) :
    spectralRemoteMatrixOperator (spectralRemoteOperatorMatrix A) = A :=
  spectralRemoteMatrixEquiv.apply_symm_apply A

theorem spectralRemoteOperatorMatrix_inverse (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteOperatorMatrix (spectralRemoteMatrixOperator M) = M :=
  spectralRemoteMatrixEquiv.symm_apply_apply M

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlockOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matrix block projection and Sylvester inverse as operators on the
actual four-dimensional remote state space. -/

namespace DefocusingNLS

theorem spectralRemoteBlockOperator_apply (A : SpectralRemoteOperator) :
    spectralRemoteBlockOperator A =
      spectralRemoteMatrixOperator (spectralRemoteBlockPart (spectralRemoteOperatorMatrix A)) := rfl

theorem spectralRemoteBlockPart_idempotent (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteBlockPart (spectralRemoteBlockPart M) = spectralRemoteBlockPart M := by
  ext i j
  by_cases h : spectralRemoteBlock i = spectralRemoteBlock j <;>
    simp [spectralRemoteBlockPart,h]

theorem spectralRemoteBlockOperator_idempotent (A : SpectralRemoteOperator) :
    spectralRemoteBlockOperator (spectralRemoteBlockOperator A) = spectralRemoteBlockOperator A := by
  simp only [spectralRemoteBlockOperator_apply,spectralRemoteOperatorMatrix_inverse,
    spectralRemoteBlockPart_idempotent]

theorem spectralRemoteSylvesterOperator_commutator (r : ℝ) (hr : r ≠ 0)
    (lambda : SpectralRemoteIndex → ℂ)
    (hgap : ∀ i j, spectralRemoteBlock i ≠ spectralRemoteBlock j → lambda i ≠ lambda j)
    (A : SpectralRemoteOperator) :
    let D := spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i))
    D*spectralRemoteSylvesterOperator r lambda A-
      spectralRemoteSylvesterOperator r lambda A*D = spectralRemoteBlockOperator A-A := by
  dsimp only
  change spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i))*
      spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A))-
    spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A))*
      spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i)) =
    spectralRemoteMatrixOperator (spectralRemoteBlockPart (spectralRemoteOperatorMatrix A))-A
  rw [← spectralRemoteMatrixOperator_mul,← spectralRemoteMatrixOperator_mul,
    ← spectralRemoteMatrixOperator_sub,spectralRemote_sylvester r hr lambda _ hgap,
    spectralRemoteMatrixOperator_sub,spectralRemoteMatrixOperator_inverse]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteHadamardOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed linear map lifts entrywise multipliers to Sylvester operators. -/

namespace DefocusingNLS

theorem spectralRemoteSylvesterOperator_hadamard (r : ℝ) (lambda : SpectralRemoteIndex → ℂ) :
    spectralRemoteSylvesterOperator r lambda =
      spectralRemoteHadamardOperator (((r : ℂ)^2)⁻¹ • spectralRemoteGapMatrix lambda) := by
  apply ContinuousLinearMap.ext
  intro A
  change spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A)) = _
  rw [spectralRemoteHadamardOperator_apply]
  congr 1
  ext i j
  by_cases h : spectralRemoteBlock i = spectralRemoteBlock j
  · simp [spectralRemoteOffChange,spectralRemoteGapMatrix,h]
  · simp only [spectralRemoteOffChange,spectralRemoteGapMatrix,h,ite_false, if_false,
      Matrix.hadamard_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSylvesterSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for the actual, separated remote Sylvester inverse. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_gap_entries_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    HasUniformLogJetBound L 0
      (fun n t (ij : SpectralRemoteIndex × SpectralRemoteIndex) =>
        spectralRemoteGapMatrix (spectralRemoteDiagonalRoot (c n t)) ij.1 ij.2) := by
  apply HasUniformLogJetBound.pi
  rintro ⟨i,j⟩
  by_cases hij : spectralRemoteBlock i = spectralRemoteBlock j
  · simpa only [spectralRemoteGapMatrix,hij,ite_true, if_true] using
      (HasUniformLogJetBound.zero (L := L) 0 :
        HasUniformLogJetBound L 0 (fun _ _ => (0 : ℂ)))
  · simpa only [spectralRemoteGapMatrix,hij,ite_false, if_false] using
      (spectralRemote_gap_inverse_symbol hc hsmall i j hij).neg

theorem spectralRemote_sylvester_uniform_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} (hL : Tendsto L atTop atTop)
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    HasUniformLogJetBound L (-2) (fun n t => spectralRemoteSylvesterOperator
      (Real.exp t) (spectralRemoteDiagonalRoot (c n t))) := by
  have hgap := spectralRemote_gap_entries_symbol hc hsmall
  have he : HasUniformLogJetBound L (-2) (fun (_ : ℕ) (t : ℝ) => (Real.exp (-2*t) : ℂ)) := by
    simpa only [Complex.real_smul,mul_one] using
      HasUniformLogJetBound.of_single (HasLogJetBound.exponential (-2) (1 : ℂ)) hL
  have hp : HasUniformLogJetBound L (-2)
      (fun n t => (Real.exp (-2*t) : ℂ) • (fun ij : SpectralRemoteIndex × SpectralRemoteIndex =>
        spectralRemoteGapMatrix (spectralRemoteDiagonalRoot (c n t)) ij.1 ij.2)) := by
    simpa only [add_zero,ContinuousLinearMap.lsmul_apply] using
      he.bilinear hgap (ContinuousLinearMap.lsmul ℝ ℂ)
  have hres := hp.map (B := SpectralRemoteSuperOperator) {
    toFun := fun v => spectralRemoteHadamardOperatorL (fun i j => v (i,j))
    map_add' := by
      intro v w
      change spectralRemoteHadamardOperatorL
        ((fun i j => v (i,j))+(fun i j => w (i,j))) = _
      exact map_add spectralRemoteHadamardOperatorL _ _
    map_smul' := by
      intro a v
      change spectralRemoteHadamardOperatorL (a • (fun i j => v (i,j))) = _
      exact map_smul spectralRemoteHadamardOperatorL _ _
    cont := spectralRemoteHadamardOperatorL.continuous.comp
      (continuous_pi (fun i => continuous_pi (fun j => continuous_apply (i,j)))) }
  have hident (t : ℝ) : (((Real.exp t : ℝ) : ℂ)^2)⁻¹ = (Real.exp (-2*t) : ℂ) := by
    norm_cast
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    norm_num
  convert hres using 1
  all_goals try with_reducible_and_instances rfl
  funext n t
  rw [spectralRemoteSylvesterOperator_hadamard,hident]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite block reduction for the actual remote leading roots. The
Sylvester equations and all uniform derivative bounds are discharged here. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_root_sylvester
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X : SpectralRemoteOperator,
      spectralRemoteLeadingOperator (c n t) t*
        spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t)) X-
      spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t)) X*
        spectralRemoteLeadingOperator (c n t) t = spectralRemoteBlockOperator X-X := by
  filter_upwards [hsmall] with n hn
  intro t ht X
  exact spectralRemoteSylvesterOperator_commutator (Real.exp t) (Real.exp_pos t).ne'
    (spectralRemoteDiagonalRoot (c n t))
    (fun i j hij => sub_ne_zero.mp (norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
        (spectralRemote_block_gap (c n t) (hn t ht) i j hij)))) X

theorem spectralRemote_root_reduction
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} (hL : Tendsto L atTop atTop)
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (B : ℕ → ℝ → SpectralRemoteOperator) (hB : HasUniformLogJetBound L 0 B) (m : ℕ) :
    let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
    let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
    let d := spectralRemoteReductionData Lambda B spectralRemoteBlockOperator K m
    let T := spectralRemoteReductionFrame Lambda B spectralRemoteBlockOperator K m
    HasUniformLogJetBound L 0 d.1 ∧
    HasUniformLogJetBound L (-2*(m : ℝ)) d.2 ∧
    HasUniformLogJetBound L (-2) (fun n t => T n t-1) ∧
    HasUniformLogJetBound L 0 (fun n t => Ring.inverse (T n t)) ∧
    (∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      spectralRemoteBlockOperator (d.1 n t) = d.1 n t ∧
      IsUnit (T n t) ∧ ‖T n t‖ ≤ 2 ∧ ‖Ring.inverse (T n t)‖ ≤ 2 ∧
      HasDerivAt (T n) ((Lambda n t+B n t)*T n t-T n t*(Lambda n t+d.1 n t+d.2 n t)) t) := by
  dsimp only
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  have hK := spectralRemote_sylvester_uniform_symbol hL hc hsmall
  have hcomm := spectralRemote_root_sylvester hsmall
  have hd := spectralRemote_finite_reduction hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  have hframe := spectralRemote_reduction_frame_symbol hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  have hinv := spectralRemote_reduction_frame_inverse_symbol hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  have hu := spectralRemote_reduction_frame_inverse hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  have he := spectralRemote_reduction_frame_equation hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  refine ⟨hd.1,hd.2.1,hframe,hinv,?_⟩
  filter_upwards [hd.2.2,hu,he] with n hn hun hen
  intro t ht
  exact ⟨hn t ht,(hun t ht).1,(hun t ht).2.1,(hun t ht).2.2,hen t ht⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEulerState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact logarithmic coordinates used by the remote block reduction. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemoteEulerState_hasDerivAt
    (f g : ℝ → ℂ) (t : ℝ) (z : ℂ)
    (hf : HasDerivAt f (g (Real.exp t)) (Real.exp t))
    (hg : HasDerivAt g z (Real.exp t)) :
    HasDerivAt (spectralRemoteEulerState f g)
      ((Real.exp t : ℂ)*g (Real.exp t),z-g (Real.exp t)/(Real.exp t : ℂ)) t := by
  have he := Real.hasDerivAt_exp t
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he
  have hgf := hg.scomp t he
  have hq := hgf.div hr (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
  have hp := (hf.scomp t he).prodMk hq
  apply hp.congr_deriv
  apply Prod.ext
  · simp only [Complex.real_smul,mul_comm]
  · simp only [Complex.ofRealCLM_apply,Complex.real_smul,Function.comp_apply]
    field_simp

theorem spectralRemoteEulerState_equation
    (f g : ℝ → ℂ) (t h b a sigma omega eta : ℝ) (D C v : ℂ)
    (hf : HasDerivAt f (g (Real.exp t)) (Real.exp t))
    (hg : HasDerivAt g
      (-(11/(Real.exp t : ℂ)+(h : ℂ)*Complex.I*(Real.exp t : ℂ)/2)*g (Real.exp t)+
        (-(b : ℂ)-(h : ℂ)*Complex.I*((a : ℂ)+(sigma : ℂ)+Complex.I*(omega : ℂ))+
          (eta : ℂ)/(Real.exp t : ℂ)^2)*f (Real.exp t)+D*f (Real.exp t)+C*v)
      (Real.exp t)) :
    HasDerivAt (spectralRemoteEulerState f g)
      (spectralRemoteEulerChannelField h b a sigma omega eta D C v t
        (spectralRemoteEulerState f g t)) t := by
  dsimp only [spectralRemoteEulerChannelField]
  have hp := spectralRemoteEulerState_hasDerivAt f g t _ hf hg
  have he2 : (Real.exp (-2*t) : ℂ) = ((Real.exp t : ℂ)^2)⁻¹ := by
    norm_cast
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    norm_num
  have he4 : (Real.exp (-4*t) : ℂ) = ((Real.exp t : ℂ)^4)⁻¹ := by
    norm_cast
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    norm_num
  apply hp.congr_deriv
  apply Prod.ext
  · dsimp only [spectralRemoteEulerState]
    field_simp
  · dsimp only [spectralRemoteEulerState]
    simp only [Complex.ofReal_add,Complex.ofReal_mul]
    rw [he2,he4]
    have hr : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    field_simp [hr]
    ring_nf
    simp only [Complex.I_sq]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEigenpair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual harmonic radial eigenpair satisfies the remote Euler system. -/

namespace DefocusingNLS

private theorem second_projections (Y : ℝ → SpectralRemoteSpace) (Z : SpectralRemoteSpace)
    (r : ℝ) (hY : HasDerivAt Y Z r) :
    HasDerivAt (fun x => (Y x).1.2) Z.1.2 r ∧
    HasDerivAt (fun x => (Y x).2.2) Z.2.2 r := by
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hY
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r hY
  constructor
  · simpa only [Function.comp_def,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hp
  · simpa only [Function.comp_def,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hm

private theorem plus_acceleration (a b eta r : ℝ) (lam x y D C w : ℂ) :
    -(11/(r : ℂ)+Complex.I*(r : ℂ)/2)*y-
      (-Complex.I*(-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)/2-(eta : ℂ)/(r : ℂ)^2)*x+D*x+C*w =
    -(11/(r : ℂ)+(1 : ℂ)*Complex.I*(r : ℂ)/2)*y+
      (-(b : ℂ)-(1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
        (eta : ℂ)/(r : ℂ)^2)*x+D*x+C*w := by
  have hl : lam = (lam.re : ℂ)+Complex.I*(lam.im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im lam).symm
  conv_lhs => rw [hl]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem minus_acceleration (a b eta r : ℝ) (lam x y D C w : ℂ) :
    -(11/(r : ℂ)-Complex.I*(r : ℂ)/2)*y-
      (Complex.I*(-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam)/2-(eta : ℂ)/(r : ℂ)^2)*x+D*x+C*w =
    -(11/(r : ℂ)+(-1 : ℂ)*Complex.I*(r : ℂ)/2)*y+
      (-(b : ℂ)-(-1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
        (eta : ℂ)/(r : ℂ)^2)*x+D*x+C*w := by
  have hl : lam = (lam.re : ℂ)+Complex.I*(lam.im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im lam).symm
  conv_lhs => rw [hl]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem spectralRemoteEigenpair_accelerations
    (a b eta : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) (t : ℝ) :
    let r := Real.exp t
    HasDerivAt (deriv f)
      (-(11/(r : ℂ)+(1 : ℂ)*Complex.I*(r : ℂ)/2)*deriv f r+
        (-(b : ℂ)-(1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
          (eta : ℂ)/(r : ℂ)^2)*f r+
          spectralDiagonalCoefficient m (Q r)*f r+spectralCrossCoefficient m (Q r)*g r) r ∧
    HasDerivAt (deriv g)
      (-(11/(r : ℂ)+(-1 : ℂ)*Complex.I*(r : ℂ)/2)*deriv g r+
        (-(b : ℂ)-(-1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
          (eta : ℂ)/(r : ℂ)^2)*g r+
          star (spectralDiagonalCoefficient m (Q r))*g r+
          star (spectralCrossCoefficient m (Q r))*f r) r := by

  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos t
  have hd := harmonicRadialState_hasDerivAt a b m Q f g (eta : ℂ) lam hf hg he r hr
  have hpf : HasDerivAt f (deriv f r) r := (hf.differentiable (by norm_num) r).hasDerivAt
  have hpg : HasDerivAt g (deriv g r) r := (hg.differentiable (by norm_num) r).hasDerivAt
  obtain ⟨hpd,hmd⟩ := second_projections _ _ r hd
  have hp' : HasDerivAt (deriv f)
      (-(11/(r : ℂ)+(1 : ℂ)*Complex.I*(r : ℂ)/2)*deriv f r+
        (-(b : ℂ)-(1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
          (eta : ℂ)/(r : ℂ)^2)*f r+
          spectralDiagonalCoefficient m (Q r)*f r+spectralCrossCoefficient m (Q r)*g r) r := by
    apply hpd.congr_deriv
    exact plus_acceleration a b eta r lam _ _ _ _ _
  have hm' : HasDerivAt (deriv g)
      (-(11/(r : ℂ)+(-1 : ℂ)*Complex.I*(r : ℂ)/2)*deriv g r+
        (-(b : ℂ)-(-1 : ℂ)*Complex.I*((a : ℂ)+(lam.re : ℂ)+Complex.I*(lam.im : ℂ))+
          (eta : ℂ)/(r : ℂ)^2)*g r+
          star (spectralDiagonalCoefficient m (Q r))*g r+
          star (spectralCrossCoefficient m (Q r))*f r) r := by
    apply hmd.congr_deriv
    exact minus_acceleration a b eta r lam _ _ _ _ _
  exact ⟨hp',hm'⟩

theorem spectralRemoteEigenpair_plus
    (a b eta : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) (t : ℝ) :
    HasDerivAt (spectralRemoteEulerState f (deriv f))
      (spectralRemoteEulerChannelField 1 b a lam.re lam.im eta
        (spectralDiagonalCoefficient m (Q (Real.exp t)))
        (spectralCrossCoefficient m (Q (Real.exp t))) (g (Real.exp t)) t
        (spectralRemoteEulerState f (deriv f) t)) t := by
  have hd := (hf.differentiable (by norm_num) (Real.exp t)).hasDerivAt
  have ha := (spectralRemoteEigenpair_accelerations a b eta m Q f g lam hf hg he t).1
  exact spectralRemoteEulerState_equation f (deriv f) t 1 b a lam.re lam.im eta
    (spectralDiagonalCoefficient m (Q (Real.exp t)))
    (spectralCrossCoefficient m (Q (Real.exp t))) (g (Real.exp t)) hd ha

theorem spectralRemoteEigenpair_minus
    (a b eta : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) (t : ℝ) :
    HasDerivAt (spectralRemoteEulerState g (deriv g))
      (spectralRemoteEulerChannelField (-1) b a lam.re lam.im eta
        (star (spectralDiagonalCoefficient m (Q (Real.exp t))))
        (star (spectralCrossCoefficient m (Q (Real.exp t)))) (f (Real.exp t)) t
        (spectralRemoteEulerState g (deriv g) t)) t := by
  have hd := (hg.differentiable (by norm_num) (Real.exp t)).hasDerivAt
  have ha := (spectralRemoteEigenpair_accelerations a b eta m Q f g lam hf hg he t).2
  exact spectralRemoteEulerState_equation g (deriv g) t (-1) b a lam.re lam.im eta
    (star (spectralDiagonalCoefficient m (Q (Real.exp t))))
    (star (spectralCrossCoefficient m (Q (Real.exp t)))) (f (Real.exp t)) hd
      (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using ha)

theorem spectralRemoteEigenpairState_hasDerivAt
    (a b eta : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) (t : ℝ) :
    HasDerivAt (spectralRemoteEigenpairState f g)
      (spectralRemoteEulerField a b lam.re lam.im eta
        (spectralDiagonalCoefficient m (Q (Real.exp t)))
        (spectralCrossCoefficient m (Q (Real.exp t))) t
        (spectralRemoteEigenpairState f g t)) t := by
  exact (spectralRemoteEigenpair_plus a b eta m Q f g lam hf hg he t).prodMk
    (spectralRemoteEigenpair_minus a b eta m Q f g lam hf hg he t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRobinBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Undoing the remote eigenvector frame gives the exact scalar Robin phase,
including the radial Liouville factor and the centrifugal correction. -/

namespace DefocusingNLS

theorem spectralRemote_robin_phase_bound (h c F E : ℝ) (hh : h^2 = 1)
    (hE : 0 < E) (hc : |c| ≤ 1/32) (hF : 0 ≤ F)
    (hFG : |F-E^2*(1/16-c)| ≤ 2) :
    ‖(E : ℂ)*homogeneousSpectralLocalizationRemoteRoot h 1 c+
      homogeneousSpectralLocalizationSlope h E-(h : ℂ)*Complex.I*(Real.sqrt F : ℂ)‖ ≤ 22/E := by
  let s := Real.sqrt (1/16-c)
  let f := Real.sqrt F
  have hc' := (abs_le.mp hc).2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hf0 : 0 ≤ f := Real.sqrt_nonneg _
  have hs2 : s^2 = 1/16-c := Real.sq_sqrt (by linarith)
  have hf2 : f^2 = F := Real.sq_sqrt hF
  have hs : 1/8 ≤ s := by nlinarith
  have hprod : |f-E*s| *(f+E*s) ≤ 2 := by
    have he : (f-E*s)*(f+E*s) = F-E^2*(1/16-c) := by nlinarith [hs2,hf2]
    have hh' := hFG
    rw [← he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ f+E*s)] at hh'
    exact hh'
  have hd : |f-E*s| ≤ 16/E := by
    apply (le_div_iff₀ hE).mpr
    nlinarith [abs_nonneg (f-E*s),mul_le_mul_of_nonneg_left hs hE.le]
  have habs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have heq : (E : ℂ)*homogeneousSpectralLocalizationRemoteRoot h 1 c+
      homogeneousSpectralLocalizationSlope h E-(h : ℂ)*Complex.I*(Real.sqrt F : ℂ) =
      (11/(2*E) : ℝ)+(h : ℂ)*Complex.I*((E*s-f : ℝ) : ℂ) := by
    dsimp only [homogeneousSpectralLocalizationRemoteRoot,homogeneousSpectralLocalizationSlope,s,f]
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ‖((11/(2*E) : ℝ) : ℂ)‖+‖(h : ℂ)*Complex.I*((E*s-f : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = 11/(2*E)+|E*s-f| := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,Complex.norm_I,habs,
        abs_of_nonneg (by positivity : 0 ≤ 11/(2*E))]
      ring
    _ ≤ 11/(2*E)+16/E := add_le_add le_rfl (by simpa only [abs_sub_comm] using hd)
    _ ≤ 22/E := by
      apply (le_div_iff₀ hE).mpr
      field_simp
      norm_num

theorem spectralRemote_actual_robin_phase_bound (h b eta omega E : ℝ) (hh : h^2 = 1)
    (hE : 8 ≤ E) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : |h*omega/E^2+eta/E^4| ≤ 1/32) :
    ‖(E : ℂ)*homogeneousSpectralLocalizationRemoteRoot h 1 (h*omega/E^2+eta/E^4)+
      homogeneousSpectralLocalizationSlope h E-(h : ℂ)*Complex.I*
        (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E) : ℂ)‖ ≤ 22/E := by
  have hEp : 0 < E := by linarith
  let c := h*omega/E^2+eta/E^4
  let F := homogeneousSpectralLocalizationFrequency h b eta omega E
  have he : F-E^2*(1/16-c) = b-99/(4*E^2) := by
    dsimp only [F,c,homogeneousSpectralLocalizationFrequency]
    field_simp
    ring
  have hsmall : 99/(4*E^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hdiff : |F-E^2*(1/16-c)| ≤ 2 := by
    rw [he]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hb,abs_of_nonneg (by positivity : 0 ≤ 99/(4*E^2))]
      linarith)
  have hFlo : 0 ≤ F := by
    have hcu : c ≤ 1/32 := (abs_le.mp hc).2
    have hG : E^2/32 ≤ E^2*(1/16-c) := by nlinarith [sq_nonneg E]
    have hdl := (abs_le.mp hdiff).1
    nlinarith
  exact spectralRemote_robin_phase_bound h c F E hh hEp hc hFlo hdiff

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteScalarRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Conversion of the normalized velocity estimate into the actual Liouville Robin error. -/

namespace DefocusingNLS

theorem spectralRemote_scalar_robin
    (h b eta omega E K M : ℝ) (x w : ℂ) (hh : h^2 = 1)
    (hE : 8 ≤ E) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (hc : |h*omega/E^2+eta/E^4| ≤ 1/32) (hx : ‖x‖ ≤ M)
    (hw : ‖w-homogeneousSpectralLocalizationRemoteRoot h 1 (h*omega/E^2+eta/E^4)*x‖ ≤ K/E^2*M) :
    ‖homogeneousSpectralLocalizationFactor h E *
      ((E : ℂ)*w+homogeneousSpectralLocalizationSlope h E*x)-
      (h : ℂ)*Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E) : ℂ)*
        (homogeneousSpectralLocalizationFactor h E*x)‖ ≤
      ‖homogeneousSpectralLocalizationFactor h E‖*((K+22)/E)*M := by
  have hEp : 0 < E := by linarith
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  let alpha := homogeneousSpectralLocalizationRemoteRoot h 1 (h*omega/E^2+eta/E^4)
  let phase := (E : ℂ)*alpha+homogeneousSpectralLocalizationSlope h E-
    (h : ℂ)*Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E) : ℂ)
  have hphase : ‖phase‖ ≤ 22/E := spectralRemote_actual_robin_phase_bound h b eta omega E hh hE hb hb1 hc
  have he : homogeneousSpectralLocalizationFactor h E *
      ((E : ℂ)*w+homogeneousSpectralLocalizationSlope h E*x)-
      (h : ℂ)*Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E) : ℂ)*
        (homogeneousSpectralLocalizationFactor h E*x) =
      homogeneousSpectralLocalizationFactor h E*((E : ℂ)*(w-alpha*x)+phase*x) := by
    dsimp only [phase]
    ring
  rw [he,norm_mul]
  calc
    _ ≤ ‖homogeneousSpectralLocalizationFactor h E‖*
        (‖(E : ℂ)*(w-alpha*x)‖+‖phase*x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = ‖homogeneousSpectralLocalizationFactor h E‖*(E*‖w-alpha*x‖+‖phase‖*‖x‖) := by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hEp]
    _ ≤ ‖homogeneousSpectralLocalizationFactor h E‖*(E*(K/E^2*M)+(22/E)*M) := by
      gcongr
    _ = _ := by
      field_simp [hEp.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInitialFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact diagonalization of each physical remote leading block. -/

namespace DefocusingNLS

theorem spectralRemoteLeadingPart_apply (h c : ℝ) (z : ℂ × ℂ) :
    spectralRemoteLeadingPart h c z = homogeneousSpectralLocalizationRemoteField h c z := by
  apply Prod.ext
  · simp [spectralRemoteLeadingPart,spectralTwoColumns_apply,homogeneousSpectralLocalizationRemoteField]
  · simp only [spectralRemoteLeadingPart,spectralTwoColumns_apply,homogeneousSpectralLocalizationRemoteField,
      Prod.smul_snd,Prod.snd_add,smul_eq_mul]
    ring

theorem spectralRemoteInitialFramePart_diagonalizes (h c : ℝ) (hh : h^2 = 1) (hc : c ≤ 1/16) :
    spectralRemoteLeadingPart h c*spectralRemoteInitialFramePart h c =
      spectralRemoteInitialFramePart h c*homogeneousDiagonal
        (homogeneousSpectralLocalizationRemoteRoot h 1 c)
        (homogeneousSpectralLocalizationRemoteRoot h (-1) c) := by
  have hp := homogeneousSpectralLocalizationRemoteField_eigenvector h 1 c hh (by norm_num) hc
  have hm := homogeneousSpectralLocalizationRemoteField_eigenvector h (-1) c hh (by norm_num) hc
  rw [← spectralRemoteLeadingPart_apply] at hp hm
  apply ContinuousLinearMap.ext
  intro z
  simp only [mul_apply_eq_comp,spectralRemoteInitialFramePart,spectralTwoColumns_apply,
    map_add,map_smul,hp,hm,homogeneousDiagonal_apply,smul_smul]
  congr 1 <;> rw [mul_comm]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical four-coordinate eigenvector frame and its exact diagonalization. -/

namespace DefocusingNLS

theorem spectralRemoteBasis_repr (z : SpectralRemoteSpace) (i : SpectralRemoteIndex) :
    spectralRemoteBasis.repr z i =
      if i.1 = 0 then (if i.2 = 0 then z.1.1 else z.1.2)
      else (if i.2 = 0 then z.2.1 else z.2.2) := by
  rcases i with ⟨i,j⟩
  rw [spectralRemoteBasis, Module.Basis.repr_reindex_apply]
  fin_cases i <;> fin_cases j <;>
    simp [spectralRemoteIndexEquiv, Module.Basis.coe_finTwoProd_repr,
      Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

theorem spectralRemote_diagonal_operator (d : SpectralRemoteIndex → ℂ) :
    spectralRemoteMatrixOperator (Matrix.diagonal d) =
      (homogeneousDiagonal (d (0,0)) (d (0,1))).prodMap
        (homogeneousDiagonal (d (1,0)) (d (1,1))) := by
  apply ContinuousLinearMap.ext
  intro z
  apply spectralRemoteBasis.repr.injective
  ext i
  change spectralRemoteBasis.repr
    ((Matrix.diagonal d).toLin spectralRemoteBasis spectralRemoteBasis z) i = _
  rw [Matrix.repr_toLin,Matrix.mulVec_diagonal]
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [spectralRemoteBasis_repr,homogeneousDiagonal_apply]

theorem spectralRemoteInitialFrame_diagonalizes (c : Fin 2 → ℝ)
    (hc : ∀ i, c i ≤ 1/16) :
    spectralRemotePhysicalLeading c*spectralRemoteInitialFrame c =
      spectralRemoteInitialFrame c*
        spectralRemoteMatrixOperator (Matrix.diagonal (spectralRemoteDiagonalRoot c)) := by
  rw [spectralRemote_diagonal_operator]
  have hp := spectralRemoteInitialFramePart_diagonalizes 1 (c 0) (by norm_num) (hc 0)
  have hm := spectralRemoteInitialFramePart_diagonalizes (-1) (c 1) (by norm_num) (hc 1)
  apply ContinuousLinearMap.ext
  intro z
  change ((spectralRemoteLeadingPart 1 (c 0)*spectralRemoteInitialFramePart 1 (c 0)) z.1,
      (spectralRemoteLeadingPart (-1) (c 1)*spectralRemoteInitialFramePart (-1) (c 1)) z.2) = _
  rw [hp,hm]
  rfl

theorem spectralRemoteInitialFrame_unit (c : Fin 2 → ℝ)
    (hc : ∀ i, |c i| ≤ 1/32) : IsUnit (spectralRemoteInitialFrame c) := by
  have hp := (homogeneousSpectralLocalizationRemoteFrame_bounds 1 (c 0) (by norm_num) (hc 0)).1
  have hm := (homogeneousSpectralLocalizationRemoteFrame_bounds (-1) (c 1) (by norm_num) (hc 1)).1
  apply isUnit_iff_exists.mpr
  refine ⟨spectralRemoteInitialFrameInverse c,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext (spectralTwoColumns_apply_inverse _ _ z.1 hp)
      (spectralTwoColumns_apply_inverse _ _ z.2 hm)
  · apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext (spectralValueInverse_apply_columns _ _ z.1 hp)
      (spectralValueInverse_apply_columns _ _ z.2 hm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFrameTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value and velocity traces in the physical leading frame. -/

namespace DefocusingNLS

theorem spectralRemoteInitialFrame_value (c : Fin 2 → ℝ) (z : SpectralRemoteSpace) :
    spectralPhysicalValueMap (spectralRemoteInitialFrame c z) =
      spectralPhysicalValueMap z+spectralPhysicalDerivativeMap z := by
  apply Prod.ext <;> simp [spectralPhysicalValueMap,spectralPhysicalDerivativeMap,
    spectralRemoteInitialFrame,spectralRemoteInitialFramePart,spectralTwoColumns_apply]

theorem spectralRemoteInitialFrame_velocity_error (c : Fin 2 → ℝ) (z : SpectralRemoteSpace) :
    spectralPhysicalDerivativeMap (spectralRemoteInitialFrame c z)-
      homogeneousDiagonal (homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0))
        (homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1))
          (spectralPhysicalValueMap (spectralRemoteInitialFrame c z)) =
      homogeneousDiagonal
        (homogeneousSpectralLocalizationRemoteRoot 1 (-1) (c 0)-homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0))
        (homogeneousSpectralLocalizationRemoteRoot (-1) (-1) (c 1)-homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1))
          (spectralPhysicalDerivativeMap z) := by
  apply Prod.ext <;>
    simp [spectralPhysicalValueMap,spectralPhysicalDerivativeMap,spectralRemoteInitialFrame,
      spectralRemoteInitialFramePart,spectralTwoColumns_apply,homogeneousDiagonal_apply] <;> ring

theorem spectralRemoteInitialFrame_velocity_bound (c : Fin 2 → ℝ) (z : SpectralRemoteSpace)
    (hc : ∀ i, |c i| ≤ 1/32) :
    ‖spectralPhysicalDerivativeMap (spectralRemoteInitialFrame c z)-
      homogeneousDiagonal (homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0))
        (homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1))
          (spectralPhysicalValueMap (spectralRemoteInitialFrame c z))‖ ≤
      2*‖spectralPhysicalDerivativeMap z‖ := by
  rw [spectralRemoteInitialFrame_velocity_error,homogeneousDiagonal_apply]
  have hp : ‖homogeneousSpectralLocalizationRemoteRoot 1 (-1) (c 0)-
      homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (add_le_add
      (homogeneousSpectralLocalizationRemoteRoot_norm 1 (-1) (c 0) (by norm_num) (by norm_num) (hc 0))
      (homogeneousSpectralLocalizationRemoteRoot_norm 1 1 (c 0) (by norm_num) (by norm_num) (hc 0)) |>.trans_eq (by norm_num))
  have hm : ‖homogeneousSpectralLocalizationRemoteRoot (-1) (-1) (c 1)-
      homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (add_le_add
      (homogeneousSpectralLocalizationRemoteRoot_norm (-1) (-1) (c 1) (by norm_num) (by norm_num) (hc 1))
      (homogeneousSpectralLocalizationRemoteRoot_norm (-1) 1 (c 1) (by norm_num) (by norm_num) (hc 1)) |>.trans_eq (by norm_num))
  rw [Prod.norm_def]
  apply max_le
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _) (by norm_num))
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le _) (by norm_num))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteValueAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small incoming part controls the full remote state by its physical values. -/

namespace DefocusingNLS

theorem spectralRemote_value_norm_le (z : SpectralRemoteSpace) :
    ‖spectralPhysicalValueMap z‖ ≤ ‖z‖ := by
  change max ‖z.1.1‖ ‖z.2.1‖ ≤ max ‖z.1‖ ‖z.2‖
  exact max_le ((norm_fst_le z.1).trans (le_max_left _ _))
    ((norm_fst_le z.2).trans (le_max_right _ _))

theorem spectralRemote_velocity_norm_le (z : SpectralRemoteSpace) :
    ‖spectralPhysicalDerivativeMap z‖ ≤ ‖z‖ := by
  change max ‖z.1.2‖ ‖z.2.2‖ ≤ max ‖z.1‖ ‖z.2‖
  exact max_le ((norm_snd_le z.1).trans (le_max_left _ _))
    ((norm_snd_le z.2).trans (le_max_right _ _))

theorem spectralRemote_norm_trace (z : SpectralRemoteSpace) :
    ‖z‖ = max ‖spectralPhysicalValueMap z‖ ‖spectralPhysicalDerivativeMap z‖ := by
  change max (max ‖z.1.1‖ ‖z.1.2‖) (max ‖z.2.1‖ ‖z.2.2‖) = _
  exact max_max_max_comm _ _ _ _

theorem spectralRemote_small_incoming (c : Fin 2 → ℝ) (T : SpectralRemoteOperator)
    (z : SpectralRemoteSpace) (eps : ℝ) (heps : 0 ≤ eps) (hsmall : eps ≤ 1/6)
    (hT : ‖T-1‖ ≤ eps) (hin : ‖spectralPhysicalDerivativeMap z‖ ≤ eps*‖z‖) :
    ‖z‖ ≤ 2*‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖ ∧
    ‖spectralPhysicalDerivativeMap (T z)‖ ≤ 2*eps*‖z‖ := by
  have herr : ‖T z-z‖ ≤ eps*‖z‖ := by
    calc
      _ = ‖(T-1) z‖ := by rw [sub_apply]; rfl
      _ ≤ ‖T-1‖*‖z‖ := (T-1).le_opNorm z
      _ ≤ _ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  have hI : ‖spectralPhysicalDerivativeMap (T z)‖ ≤ 2*eps*‖z‖ := by
    calc
      _ = ‖spectralPhysicalDerivativeMap (T z-z)+spectralPhysicalDerivativeMap z‖ := by rw [map_sub,sub_add_cancel]
      _ ≤ ‖spectralPhysicalDerivativeMap (T z-z)‖+‖spectralPhysicalDerivativeMap z‖ := norm_add_le _ _
      _ ≤ eps*‖z‖+eps*‖z‖ := add_le_add ((spectralRemote_velocity_norm_le _).trans herr) hin
      _ = _ := by ring
  have hv : ‖spectralPhysicalValueMap z-spectralPhysicalValueMap (T z)‖ ≤ eps*‖z‖ := by
    rw [norm_sub_rev,← map_sub]
    exact (spectralRemote_value_norm_le _).trans herr
  have hW : ‖spectralPhysicalValueMap (T z)‖ ≤
      ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖+2*eps*‖z‖ := by
    calc
      _ = ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))-
          spectralPhysicalDerivativeMap (T z)‖ := by
        rw [spectralRemoteInitialFrame_value,add_sub_cancel_right]
      _ ≤ ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖+
          ‖spectralPhysicalDerivativeMap (T z)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hI _
  have hV : ‖spectralPhysicalValueMap z‖ ≤
      ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖+3*eps*‖z‖ := by
    have hh : ‖spectralPhysicalValueMap z‖ ≤
        ‖spectralPhysicalValueMap z-spectralPhysicalValueMap (T z)‖+‖spectralPhysicalValueMap (T z)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (spectralPhysicalValueMap z-spectralPhysicalValueMap (T z)) (spectralPhysicalValueMap (T z))
    nlinarith
  have hz : ‖z‖ ≤ ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖+3*eps*‖z‖ := by
    have hrest : ‖spectralPhysicalDerivativeMap z‖ ≤
        ‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖+3*eps*‖z‖ := by
      nlinarith [norm_nonneg (spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))),
        norm_nonneg z]
    exact (spectralRemote_norm_trace z).le.trans (max_le hV hrest)
  refine ⟨?_,hI⟩
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)]

theorem spectralRemote_small_incoming_velocity (c : Fin 2 → ℝ) (T : SpectralRemoteOperator)
    (z : SpectralRemoteSpace) (eps : ℝ) (heps : 0 ≤ eps) (hsmall : eps ≤ 1/6)
    (hc : ∀ i, |c i| ≤ 1/32) (hT : ‖T-1‖ ≤ eps)
    (hin : ‖spectralPhysicalDerivativeMap z‖ ≤ eps*‖z‖) :
    ‖spectralPhysicalDerivativeMap (spectralRemoteInitialFrame c (T z))-
      homogeneousDiagonal (homogeneousSpectralLocalizationRemoteRoot 1 1 (c 0))
        (homogeneousSpectralLocalizationRemoteRoot (-1) 1 (c 1))
          (spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z)))‖ ≤
      8*eps*‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖ := by
  obtain ⟨hz,hI⟩ := spectralRemote_small_incoming c T z eps heps hsmall hT hin
  calc
    _ ≤ 2*‖spectralPhysicalDerivativeMap (T z)‖ := spectralRemoteInitialFrame_velocity_bound c (T z) hc
    _ ≤ 2*(2*eps*‖z‖) := mul_le_mul_of_nonneg_left hI (by norm_num)
    _ ≤ 8*eps*‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖ := by nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePairRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel Liouville Robin estimate follows from the small incoming coordinates. -/

namespace DefocusingNLS

theorem spectralRemoteLiouvilleState_value_norm (E : ℝ) (hE : 0 < E) (z : SpectralRemoteSpace) :
    ‖spectralPhysicalValueMap (spectralRemoteLiouvilleState E z)‖ =
      E^(11/2 : ℝ)*‖spectralPhysicalValueMap z‖ := by
  have hh := homogeneousDiagonal_norm (homogeneousSpectralLocalizationFactor 1 E)
    (homogeneousSpectralLocalizationFactor (-1) E) (E^(11/2 : ℝ))
      (Real.rpow_nonneg hE.le _) (homogeneousSpectralLocalizationFactor_norm 1 E hE)
      (homogeneousSpectralLocalizationFactor_norm (-1) E hE) (spectralPhysicalValueMap z)
  rw [homogeneousDiagonal_apply] at hh
  exact hh

theorem spectralRemote_pair_robin
    (b eta omega E K : ℝ) (z : SpectralRemoteSpace) (hE : 8 ≤ E)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (hcp : |omega/E^2+eta/E^4| ≤ 1/32)
    (hcm : |-omega/E^2+eta/E^4| ≤ 1/32)
    (hw : ‖spectralPhysicalDerivativeMap z-
      homogeneousDiagonal
        (homogeneousSpectralLocalizationRemoteRoot 1 1 (omega/E^2+eta/E^4))
        (homogeneousSpectralLocalizationRemoteRoot (-1) 1 (-omega/E^2+eta/E^4))
        (spectralPhysicalValueMap z)‖ ≤ K/E^2*‖spectralPhysicalValueMap z‖) :
    let q := spectralRemoteLiouvilleState E z
    ‖spectralPhysicalDerivativeMap q-
      homogeneousDiagonal
        (Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 b eta omega E) : ℂ))
        (-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E) : ℂ))
          (spectralPhysicalValueMap q)‖ ≤
      ((K+22)/E)*‖spectralPhysicalValueMap q‖ := by
  let M := ‖spectralPhysicalValueMap z‖
  have hEp : 0 < E := by linarith
  rw [homogeneousDiagonal_apply] at hw
  change ‖(z.1.2-homogeneousSpectralLocalizationRemoteRoot 1 1 (omega/E^2+eta/E^4)*z.1.1,
    z.2.2-homogeneousSpectralLocalizationRemoteRoot (-1) 1 (-omega/E^2+eta/E^4)*z.2.1)‖ ≤ K/E^2*M at hw
  have hp := spectralRemote_scalar_robin 1 b eta omega E K M z.1.1 z.1.2
    (by norm_num) hE hb hb1 hK (by simpa only [one_mul] using hcp)
    (norm_fst_le (spectralPhysicalValueMap z))
    (by simpa only [Prod.fst,one_mul] using (norm_fst_le _).trans hw)
  have hm := spectralRemote_scalar_robin (-1) b eta omega E K M z.2.1 z.2.2
    (by norm_num) hE hb hb1 hK (by simpa only [neg_one_mul] using hcm)
    (norm_snd_le (spectralPhysicalValueMap z))
    (by simpa only [Prod.snd,neg_one_mul] using (norm_snd_le _).trans hw)
  rw [homogeneousSpectralLocalizationFactor_norm 1 E hEp] at hp
  rw [homogeneousSpectralLocalizationFactor_norm (-1) E hEp] at hm
  dsimp only
  rw [spectralRemoteLiouvilleState_value_norm E hEp]
  rw [homogeneousDiagonal_apply]
  change max
    ‖homogeneousSpectralLocalizationFactor 1 E*((E : ℂ)*z.1.2+homogeneousSpectralLocalizationSlope 1 E*z.1.1)-
      Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 b eta omega E) : ℂ)*
        (homogeneousSpectralLocalizationFactor 1 E*z.1.1)‖
    ‖homogeneousSpectralLocalizationFactor (-1) E*((E : ℂ)*z.2.2+homogeneousSpectralLocalizationSlope (-1) E*z.2.1)-
      (-Complex.I)*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E) : ℂ)*
        (homogeneousSpectralLocalizationFactor (-1) E*z.2.1)‖ ≤ ((K+22)/E)*(E^(11/2 : ℝ)*M)
  apply max_le
  · simpa only [Complex.ofReal_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hp
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,neg_mul,mul_neg,one_mul,
      mul_assoc,mul_left_comm,mul_comm] using hm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalLiouvillePair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual radial eigenpair in the physical coordinates used by the
two scalar Green operators. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_remote (f g : ℝ → ℂ) (t : ℝ) :
    spectralPhysicalLiouvillePair f g (Real.exp t) =
      spectralRemoteLiouvilleState (Real.exp t) (spectralRemoteEigenpairState f g t) := by
  have hne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  simp only [spectralPhysicalLiouvillePair, homogeneousSpectralLocalizationState,
    spectralRemoteLiouvilleState, spectralRemoteEigenpairState, spectralRemoteEulerState]
  simp only [mul_div_cancel₀ _ hne]

theorem spectralPhysicalLiouvillePair_equation
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    let q := spectralPhysicalLiouvillePair f g
    HasDerivAt (fun t => (q t).1)
      (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency 1 b eta lam.im r : ℂ)+
          Complex.I*((a+lam.re-3 : ℝ) : ℂ)) (q r).1+
        (0,spectralShellPlusForcing m (Q r) r (q r))) r ∧
    HasDerivAt (fun t => (q t).2)
      (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r : ℂ)+
          Complex.I*((-(a+lam.re-3) : ℝ) : ℂ)) (q r).2+
        (0,spectralShellMinusForcing m (Q r) r (q r))) r := by
  obtain ⟨hp,hm⟩ := homogeneousSpectralLocalization_eigenpair a b eta m Q lam f g hf hg he r hr
  constructor
  · exact hp.congr_deriv (by
      apply Prod.ext <;>
        simp [spectralPhysicalLiouvillePair, spectralScalarField, spectralShellPlusForcing]
      ring)
  · exact hm.congr_deriv (by
      apply Prod.ext <;>
        simp [spectralPhysicalLiouvillePair, spectralScalarField, spectralShellMinusForcing]
      ring)

theorem spectralPhysicalLiouvillePair_continuousOn
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) :
    ContinuousOn (spectralPhysicalLiouvillePair f g) (Ioi 0) := by
  intro r hr
  obtain ⟨hp,hm⟩ := spectralPhysicalLiouvillePair_equation a b eta m Q lam f g hf hg he r hr
  exact (hp.prodMk hm).continuousAt.continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellPositiveForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The defocusing coefficient matrix remains nonnegative after the two
Liouville phase changes. This is the interior sign used for high angular modes. -/

namespace DefocusingNLS

theorem spectralDiagonalCoefficient_real (m : ℕ) (q : ℂ) :
    spectralDiagonalCoefficient m q = (((m : ℝ)+1)*‖q‖^(2*m) : ℝ) := by
  calc
    _ = ((m+1 : ℕ) : ℂ)*(q*star q)^m := by
      rw [spectralDiagonalCoefficient,mul_pow]
      ring
    _ = ((m+1 : ℕ) : ℂ)*((‖q‖ : ℂ)^2)^m := by
      rw [Complex.star_def,Complex.mul_conj']
    _ = _ := by push_cast; rw [← pow_mul]

private theorem real_diagonal_form (d : ℝ) (u : ℂ) :
    (star u*((d : ℂ)*u)).re = d*‖u‖^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

private theorem positive_pair (d : ℝ) (cp cm u v : ℂ)
    (hd : 0 ≤ d) (hp : ‖cp‖ ≤ d) (hm : ‖cm‖ ≤ d) :
    0 ≤ (star u*((d : ℂ)*u+cp*v)).re+(star v*((d : ℂ)*v+cm*u)).re := by
  have hpn : ‖star u*(cp*v)‖ ≤ d*‖u‖*‖v‖ := by
    rw [norm_mul,norm_star,norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  have hmn : ‖star v*(cm*u)‖ ≤ d*‖u‖*‖v‖ := by
    rw [norm_mul,norm_star,norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  have hpr := (abs_le.mp (Complex.abs_re_le_norm (star u*(cp*v)))).1
  have hmr := (abs_le.mp (Complex.abs_re_le_norm (star v*(cm*u)))).1
  rw [mul_add,mul_add,Complex.add_re,Complex.add_re,real_diagonal_form,real_diagonal_form]
  nlinarith [mul_nonneg hd (sq_nonneg (‖u‖-‖v‖))]

theorem spectralShellForcing_nonnegative (m : ℕ) (hm : 1 ≤ m) (Q : ℂ)
    (r : ℝ) (hr : 0 < r) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    0 ≤ (star u.1.1*spectralShellPlusForcing m Q r u).re+
      (star u.2.1*spectralShellMinusForcing m Q r u).re := by
  let d := ((m : ℝ)+1)*‖Q‖^(2*m)
  have hd : 0 ≤ d := by dsimp only [d] <;> positivity
  have hD : spectralDiagonalCoefficient m Q = (d : ℂ) := spectralDiagonalCoefficient_real m Q
  have hC : ‖spectralCrossCoefficient m Q‖ ≤ d := by
    rw [spectralCrossCoefficient_norm m hm]
    dsimp only [d]
    nlinarith [pow_nonneg (norm_nonneg Q) (2*m)]
  have hp : ‖spectralCrossCoefficient m Q*(homogeneousSpectralLocalizationFactor 1 r/
      homogeneousSpectralLocalizationFactor (-1) r)‖ ≤ d := by
    rw [norm_mul,homogeneousSpectralLocalization_phase_norm 1 r hr,mul_one]
    exact hC
  have hn : ‖star (spectralCrossCoefficient m Q)*(homogeneousSpectralLocalizationFactor (-1) r/
      homogeneousSpectralLocalizationFactor 1 r)‖ ≤ d := by
    have hphase := homogeneousSpectralLocalization_phase_norm (-1) r hr
    norm_num only [neg_neg] at hphase
    rw [norm_mul,hphase,norm_star,mul_one]
    exact hC
  have h := positive_pair d _ _ u.1.1 u.2.1 hd hp hn
  simpa only [spectralShellPlusForcing,spectralShellMinusForcing,hD,
    Complex.star_def,Complex.conj_ofReal] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedMomentum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real momentum identity for the actual forced scalar pair. -/

namespace DefocusingNLS

theorem spectralScalarForcedMomentum_hasDerivAt (q : ℝ → ℂ × ℂ) (V F : ℂ) (r : ℝ)
    (hq : HasDerivAt q (spectralScalarField V (q r)+(0,F)) r) :
    HasDerivAt (fun t => spectralScalarMomentum (q t))
      (Complex.normSq (q r).2-V.re*spectralScalarMass (q r)+(star (q r).1*F).re) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h1.star.mul h2)
  simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
    spectralScalarField,Prod.fst_add,Prod.snd_add,add_zero] at hd
  apply hd.congr_deriv
  change (star (q r).2*(q r).2+star (q r).1*(-V*(q r).1+F)).re = _
  simp only [spectralScalarMass,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralPhysicalLiouvillePair_momentum_differentiableAt
    (a b eta : ℝ) (m : ℕ) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ (fun t => spectralPairMomentum (spectralPhysicalLiouvillePair f g t)) r := by
  obtain ⟨hp,hm⟩ := spectralPhysicalLiouvillePair_equation a b eta m Q lam f g hf hg he r hr
  exact ((spectralScalarForcedMomentum_hasDerivAt _ _ _ r hp).add
    (spectralScalarForcedMomentum_hasDerivAt _ _ _ r hm)).differentiableAt

theorem spectralPhysicalLiouvillePair_momentum_deriv
    (a b eta : ℝ) (m : ℕ) (hm : 1 ≤ m) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (r : ℝ) (hr : 0 < r)
    (hp : homogeneousSpectralLocalizationFrequency 1 b eta lam.im r ≤ 0)
    (hn : homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r ≤ 0) :
    0 ≤ deriv (fun t => spectralPairMomentum (spectralPhysicalLiouvillePair f g t)) r := by
  let q := spectralPhysicalLiouvillePair f g
  obtain ⟨hqp,hqm⟩ := spectralPhysicalLiouvillePair_equation a b eta m Q lam f g hf hg he r hr
  have hd := (spectralScalarForcedMomentum_hasDerivAt (fun t => (q t).1) _ _ r hqp).add
    (spectralScalarForcedMomentum_hasDerivAt (fun t => (q t).2) _ _ r hqm)
  change 0 ≤ deriv ((fun t => spectralScalarMomentum (q t).1)+
    (fun t => spectralScalarMomentum (q t).2)) r
  rw [hd.deriv]
  have hpos := spectralShellForcing_nonnegative m hm (Q r) r hr (q r)
  have hp0 := mul_nonneg (neg_nonneg.mpr hp) (Complex.normSq_nonneg (q r).1.1)
  have hn0 := mul_nonneg (neg_nonneg.mpr hn) (Complex.normSq_nonneg (q r).2.1)
  have hd1 := Complex.normSq_nonneg (q r).1.2
  have hd2 := Complex.normSq_nonneg (q r).2.2
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,spectralScalarMass] at *
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOriginMomentum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Liouville momentum has zero right limit at the regular
origin, despite the harmless value assigned to log at zero. -/

open Set Filter Topology
namespace DefocusingNLS

private theorem transformed_momentum (A S u v : ℂ) :
    (star (A*u)*(A*(v+S*u))).re =
      ‖A‖^2*((star u*v).re+S.re*‖u‖^2) := by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralLiouville_momentum_formula (h r : ℝ) (hr : 0 < r) (u v : ℂ) :
    spectralScalarMomentum
      (homogeneousSpectralLocalizationFactor h r*u,
        homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)) =
      r^11*(star u*v).re+(11/2 : ℝ)*r^10*‖u‖^2 := by
  have hnorm : ‖homogeneousSpectralLocalizationFactor h r‖^2 = r^11 := by
    rw [homogeneousSpectralLocalizationFactor_norm h r hr,← Real.rpow_mul_natCast hr.le]
    norm_num
  have hS : (homogeneousSpectralLocalizationSlope h r).re = 11/(2*r) := by
    have hc : (11/(2*(r : ℂ)) : ℂ) = ((11/(2*r) : ℝ) : ℂ) := by push_cast; rfl
    rw [homogeneousSpectralLocalizationSlope,hc]
    norm_num [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_re]
    field_simp [hr.ne']
    norm_num
  rw [spectralScalarMomentum,transformed_momentum,hnorm,hS]
  field_simp [hr.ne']

theorem spectralLiouville_momentum_origin (h : ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    Tendsto (fun r => spectralScalarMomentum
      (homogeneousSpectralLocalizationState h (fun t => (f t,g t)) r))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => r^11*(star (f r)*g r).re+
      (11/2 : ℝ)*r^10*‖f r‖^2) := by fun_prop
  have ht : Tendsto (fun r : ℝ => r^11*(star (f r)*g r).re+
      (11/2 : ℝ)*r^10*‖f r‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (spectralLiouville_momentum_formula h r hr (f r) (g r)).symm

theorem spectralPhysicalLiouvillePair_momentum_origin (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Tendsto (fun r => spectralScalarMomentum (spectralPhysicalLiouvillePair f g r).1+
      spectralScalarMomentum (spectralPhysicalLiouvillePair f g r).2) (𝓝[>] 0) (𝓝 0) := by
  simpa only [spectralPhysicalLiouvillePair,add_zero] using
    (spectralLiouville_momentum_origin 1 f (deriv f) hf.continuous
      (hf.continuous_deriv (by norm_num))).add
    (spectralLiouville_momentum_origin (-1) g (deriv g) hg.continuous
      (hg.continuous_deriv (by norm_num)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForbiddenMomentum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! On a ball where both scalar frequencies are nonpositive, regularity
at the origin and defocusing give nonnegative boundary momentum. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_momentum_nonneg
    (a b eta : ℝ) (m : ℕ) (hm : 1 ≤ m) (Q : ℝ → ℂ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (R : ℝ) (hR : 0 < R)
    (hF : ∀ r ∈ Ioc 0 R,
      homogeneousSpectralLocalizationFrequency 1 b eta lam.im r ≤ 0 ∧
      homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r ≤ 0) :
    0 ≤ spectralPairMomentum (spectralPhysicalLiouvillePair f g R) := by
  let P := fun r => spectralPairMomentum (spectralPhysicalLiouvillePair f g r)
  have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ P r :=
    spectralPhysicalLiouvillePair_momentum_differentiableAt a b eta m Q lam f g hf hg he r hr
  have hmono : MonotoneOn P (Ioc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 R)
    · exact fun r hr => (hd r hr.1).continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr).1).differentiableWithinAt
    · intro r hr
      have hri := interior_subset hr
      exact spectralPhysicalLiouvillePair_momentum_deriv a b eta m hm Q lam f g hf hg he
        r hri.1 (hF r hri).1 (hF r hri).2
  have hzero : Tendsto P (𝓝[>] 0) (𝓝 0) :=
    spectralPhysicalLiouvillePair_momentum_origin f g hf hg
  have hle : ∀ᶠ r in 𝓝[>] 0, P r ≤ P R := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hrR
    exact hmono ⟨hr,hrR.le⟩ ⟨hR,le_rfl⟩ hrR.le
  exact le_of_tendsto hzero hle

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleStateNonzero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius Liouville transform preserves nonzero Cauchy
states of actual regular harmonic eigenpairs. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalLiouvillePair_state_zero (f g : ℝ → ℂ) (r : ℝ)
    (hz : spectralPhysicalLiouvillePair f g r = 0) : harmonicRadialState f g r = 0 := by
  have hp := congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.1) hz
  have hm := congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.1) hz
  have hdp := congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.2) hz
  have hdm := congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.2) hz
  change homogeneousSpectralLocalizationFactor 1 r*f r = 0 at hp
  change homogeneousSpectralLocalizationFactor (-1) r*g r = 0 at hm
  change homogeneousSpectralLocalizationFactor 1 r*
    (deriv f r+homogeneousSpectralLocalizationSlope 1 r*f r) = 0 at hdp
  change homogeneousSpectralLocalizationFactor (-1) r*
    (deriv g r+homogeneousSpectralLocalizationSlope (-1) r*g r) = 0 at hdm
  have hpf : f r = 0 := (mul_eq_zero.mp hp).resolve_left (Complex.exp_ne_zero _)
  have hmg : g r = 0 := (mul_eq_zero.mp hm).resolve_left (Complex.exp_ne_zero _)
  rw [hpf,mul_zero,add_zero] at hdp
  rw [hmg,mul_zero,add_zero] at hdm
  have hdf : deriv f r = 0 := (mul_eq_zero.mp hdp).resolve_left (Complex.exp_ne_zero _)
  have hdg : deriv g r = 0 := (mul_eq_zero.mp hdm).resolve_left (Complex.exp_ne_zero _)
  simp only [harmonicRadialState,hpf,hmg,hdf,hdg]
  rfl

theorem spectralPhysicalLiouvillePair_nonzero
    (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (eta lam : ℂ)
    (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q eta lam f g)
    (hn : ∃ r : ℝ, 0 < r ∧ (f r ≠ 0 ∨ g r ≠ 0)) (R : ℝ) (hR : 0 < R) :
    spectralPhysicalLiouvillePair f g R ≠ 0 := by
  intro hz
  have hs := spectralPhysicalLiouvillePair_state_zero f g R hz
  obtain ⟨r,hr,hnr⟩ := hn
  have ht := harmonicRadialState_zero_of_zero a b m Q f g eta lam hQ hf hg he R hR hs r hr
  rcases hnr with hnr | hnr
  · exact hnr (congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.1.1) ht)
  · exact hnr (congrArg (fun q : (ℂ × ℂ) × (ℂ × ℂ) => q.2.1) ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForbiddenBoundaryExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A regular nonzero defocusing eigenpair cannot have a sufficiently
accurate inward outgoing boundary condition when both channels are forbidden. -/

open Set
namespace DefocusingNLS

theorem spectralForbidden_boundary_exclusion
    (a b eta : ℝ) (m : ℕ) (hm : 1 ≤ m) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (hn : ∃ r : ℝ, 0 < r ∧ (f r ≠ 0 ∨ g r ≠ 0))
    (R E A : ℝ) (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ r ∈ Ioc 0 R,
      homogeneousSpectralLocalizationFrequency 1 b eta lam.im r ≤ 0 ∧
      homogeneousSpectralLocalizationFrequency (-1) b eta lam.im r ≤ 0)
    (Sp Sm : SpectralScalarBoundarySystem R E A)
    (c eps : ℝ) (hc : 0 < c) (heps : 0 ≤ eps) (hsmall : eps ≤ c/4)
    (hp : ((Sp.U R).2/(Sp.U R).1).re ≤ -c*(Sp.k R)^2)
    (hm' : ((Sm.U R).2/(Sm.U R).1).re ≤ -c*(Sm.k R)^2)
    (herr :
      let q := spectralPhysicalLiouvillePair f g R
      spectralShellPairNorm (Sp.k R) (Sm.k R)
        (q-(Sp.extension q.1.1 R,Sm.extension q.2.1 R)) ≤
        eps*max (Sp.k R*‖q.1.1‖) (Sm.k R*‖q.2.1‖)) : False := by
  have hflux := spectralPhysicalLiouvillePair_momentum_nonneg a b eta m hm Q lam f g hf hg he R hR hF
  have hz := spectralCoupled_boundary_zero Sp Sm hRE c eps hc heps hsmall
    (spectralPhysicalLiouvillePair f g R) hp hm' herr hflux
  exact spectralPhysicalLiouvillePair_nonzero a b m Q f g (eta : ℂ) lam hQ hf hg he hn R hR hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteCoefficientSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform logarithmic jets of the scaled angular and spectral coefficients. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_scaled_exponential_jet (a c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => c*Real.exp (a*t)) =
      fun t => a^k*c*Real.exp (a*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      have hd := ((((hasDerivAt_id t).const_mul a).exp).const_mul (a^k*c))
      simp only [id_eq,mul_one] at hd
      rw [hd.deriv]
      simp only [pow_succ]
      ring

theorem spectralRemote_scaled_exponential_symbol
    {L c : ℕ → ℝ} {a C : ℝ} (ha : a ≤ 0) (hC : 0 ≤ C)
    (hc : ∀ᶠ n in atTop, |c n| *Real.exp (a*L n) ≤ C) :
    HasUniformLogJetBound L 0 (fun n t => c n*Real.exp (a*t)) := by
  refine ⟨Eventually.of_forall (fun n =>
    (contDiff_const.mul (contDiff_const.mul contDiff_id).exp).contDiffOn),?_⟩
  intro k
  refine ⟨|a|^k*C,mul_nonneg (pow_nonneg (abs_nonneg _) _) hC,?_⟩
  filter_upwards [hc] with n hn
  intro t ht
  rw [spectralRemote_scaled_exponential_jet]
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),
    zero_mul,Real.exp_zero,mul_one]
  calc
    |a|^k*|c n| *Real.exp (a*t) = |a|^k*(|c n| *Real.exp (a*t)) := by ring
    _ ≤ |a|^k*(|c n| *Real.exp (a*L n)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg a) k)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg (c n))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.le ha)
    _ ≤ |a|^k*C := mul_le_mul_of_nonneg_left hn (pow_nonneg (abs_nonneg _) _)

theorem spectralRemote_actual_coefficient_symbol
    {L omega eta : ℕ → ℝ} (h : ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (homega : ∀ᶠ n in atTop, |omega n| *Real.exp (-2*L n) ≤ C)
    (heta : ∀ᶠ n in atTop, |eta n| *Real.exp (-4*L n) ≤ D) :
    HasUniformLogJetBound L 0
      (fun n t => h*omega n*Real.exp (-2*t)+eta n*Real.exp (-4*t)) := by
  have hw : ∀ᶠ n in atTop, |h*omega n| *Real.exp (-2*L n) ≤ |h| *C := by
    filter_upwards [homega] with n hn
    simpa only [abs_mul,mul_assoc] using mul_le_mul_of_nonneg_left hn (abs_nonneg h)
  exact (spectralRemote_scaled_exponential_symbol (by norm_num)
    (mul_nonneg (abs_nonneg h) hC) hw).add
    (spectralRemote_scaled_exponential_symbol (by norm_num) hD heta)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteLeadingSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized angular and imaginary spectral parameters give the
actual two small leading coefficients on the remote half-line. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_leading_coefficient_symbol
    {L omega eta : ℕ → ℝ}
    (homega : ∀ᶠ n in atTop, |omega n| *Real.exp (-2*L n) ≤ 1/64)
    (heta : ∀ᶠ n in atTop, |eta n| *Real.exp (-4*L n) ≤ 1/256) :
    HasUniformLogJetBound L 0 (spectralRemoteLeadingCoefficient omega eta) := by
  apply HasUniformLogJetBound.pi
  intro i
  exact spectralRemote_actual_coefficient_symbol _ (by norm_num) (by norm_num) homega heta

theorem spectralRemote_leading_coefficient_small
    {L omega eta : ℕ → ℝ}
    (homega : ∀ᶠ n in atTop, |omega n| *Real.exp (-2*L n) ≤ 1/64)
    (heta : ∀ᶠ n in atTop, |eta n| *Real.exp (-4*L n) ≤ 1/256) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i,
      |spectralRemoteLeadingCoefficient omega eta n t i| ≤ 1/32 := by
  filter_upwards [homega,heta] with n hn hn'
  intro t ht i
  change L n < t at ht
  have he2 : Real.exp (-2*t) ≤ Real.exp (-2*L n) :=
    Real.exp_le_exp.mpr (by linarith [ht])
  have he4 : Real.exp (-4*t) ≤ Real.exp (-4*L n) :=
    Real.exp_le_exp.mpr (by linarith [ht])
  have hw : |omega n| *Real.exp (-2*t) ≤ 1/64 :=
    (mul_le_mul_of_nonneg_left he2 (abs_nonneg _)).trans hn
  have he : |eta n| *Real.exp (-4*t) ≤ 1/256 :=
    (mul_le_mul_of_nonneg_left he4 (abs_nonneg _)).trans hn'
  have hs : |(if i = 0 then 1 else -1 : ℝ)| = 1 := by split_ifs <;> norm_num
  calc
    _ ≤ |(if i = 0 then 1 else -1 : ℝ)*omega n*Real.exp (-2*t)|+
        |eta n*Real.exp (-4*t)| := abs_add_le _ _
    _ = |omega n| *Real.exp (-2*t)+|eta n| *Real.exp (-4*t) := by
      simp only [abs_mul,hs,one_mul,abs_of_pos (Real.exp_pos _)]
    _ ≤ 1/32 := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Separation of the actual Euler eigenpair system into its leading and bounded parts. -/

namespace DefocusingNLS

theorem spectralRemoteBoundedOperator_apply (dp dm cp cm : ℂ) (u : SpectralRemoteSpace) :
    spectralRemoteBoundedOperator dp dm cp cm u =
      ((0,-12*u.1.2+dp*u.1.1+cp*u.2.1),(0,-12*u.2.2+dm*u.2.1+cm*u.1.1)) := rfl

theorem spectralRemoteEulerField_operator (a b sigma omega eta : ℝ) (D C : ℂ) (t : ℝ)
    (u : SpectralRemoteSpace) :
    spectralRemoteEulerField a b sigma omega eta D C t u =
      ((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading
        (spectralRemoteLeadingCoefficient (fun _ => omega) (fun _ => eta) 0 t) +
        spectralRemotePhysicalBounded a b sigma D C) u := by
  simp only [spectralRemoteEulerField,spectralRemoteEulerChannelField,
    spectralRemoteLeadingCoefficient,spectralRemotePhysicalLeading,
    ContinuousLinearMap.coe_prodMap',add_apply,smul_apply,
    spectralRemotePhysicalBounded,spectralRemoteBoundedOperator_apply]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  all_goals
    dsimp only [Prod.map]
    simp only [spectralRemoteLeadingPart_apply,homogeneousSpectralLocalizationRemoteField]
    norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEigenpairOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The original harmonic eigenpair supplies the physical operator equation used by reduction. -/

namespace DefocusingNLS

theorem spectralRemoteEigenpairState_operator
    (a b eta : ℝ) (m : ℕ) (Q f g : ℝ → ℂ) (lam : ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g) (t : ℝ) :
    HasDerivAt (spectralRemoteEigenpairState f g)
      (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading
        (spectralRemoteLeadingCoefficient (fun _ => lam.im) (fun _ => eta) 0 t)+
        spectralRemotePhysicalBounded a b lam.re
          (spectralDiagonalCoefficient m (Q (Real.exp t)))
          (spectralCrossCoefficient m (Q (Real.exp t))))
            (spectralRemoteEigenpairState f g t)) t := by
  have hd := spectralRemoteEigenpairState_hasDerivAt a b eta m Q f g lam hf hg he t
  rwa [spectralRemoteEulerField_operator] at hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteCompositionGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A finite composition estimate for the coarse derivative growth of the
exterior profile. The outer polynomial degree does not enter the bound. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_composition_growth
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : ℝ → A) (g : A → B) (L t C D K : ℝ) (k : ℕ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (hg : ContDiff ℝ ∞ g)
    (ht : L < t) (ht0 : 0 ≤ t) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (houter : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i g (f t)‖ ≤ K)
    (hinner : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedDeriv i f t‖ ≤ D*Real.exp (C*t)) :
    ‖iteratedDeriv k (fun s => g (f s)) t‖ ≤
      ((k.factorial : ℝ)*K*D^k)*Real.exp ((k : ℝ)*C*t) := by
  have hbase : 1 ≤ D*Real.exp (C*t) :=
    one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp_iff.mpr (mul_nonneg hC ht0))
  have hb := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ isOpen_Ioi.uniqueDiffOn (mapsTo_univ _ _) ht
    (by simpa only [iteratedFDerivWithin_univ] using houter)
    (fun i hi hik => by
      rw [HasUniformLogJetBound.norm_jet_within f hf ht i]
      exact (hinner i hi hik).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hbase hi))
  rw [HasUniformLogJetBound.norm_jet_within _ (hg.comp_contDiffOn hf) ht k] at hb
  apply hb.trans_eq
  rw [mul_pow,← Real.exp_nat_mul]
  rw [show (k : ℝ)*(C*t) = (k : ℝ)*C*t by ring]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteJetOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-order spatial jet estimates for the actual exterior vector field. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem spectralRemote_linear_jet (A : E →L[ℝ] F) (x : E) (k : ℕ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hx : ‖A x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k A x‖ ≤ M := by
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (A : E → F) = fun _ => A := by
      funext y
      exact A.hasFDerivAt.fderiv
    rw [he]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hA
    | succ k => simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using hM

theorem spectralRemote_right_jet (A : E →L[ℝ] F) (hA : ‖A‖ ≤ 1)
    (f : F → G) (hf : ContDiff ℝ ∞ f) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ k f (A x)‖ := by
  rw [A.iteratedFDeriv_comp_right hf x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hp : (∏ _i : Fin k, ‖A‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg A) hA
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _)

theorem spectralRemote_time_exp_jet (x : ℝ × E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ × E => Real.exp (2*y.1)) x‖ ≤
      2^k*Real.exp (2*x.1) := by
  have h := spectralRemote_right_jet (ContinuousLinearMap.fst ℝ ℝ E)
    (ContinuousLinearMap.norm_fst_le ..) (fun t : ℝ => Real.exp (2*t))
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) x k
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_exp_const_mul] at h
  simpa only [ContinuousLinearMap.coe_fst',Function.comp_def,Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos (Real.exp_pos _)] using h

theorem spectralRemote_state_linear_jet (A : E →L[ℝ] F) (x : ℝ × E)
    (M : ℝ) (hM : 1 ≤ M) (hx : ‖x.2‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ × E => A y.2) x‖ ≤ ‖A‖*M := by
  let T := A.comp (ContinuousLinearMap.snd ℝ ℝ E)
  apply spectralRemote_linear_jet T x k (‖A‖*M) (by positivity)
  · exact (A.opNorm_comp_le (ContinuousLinearMap.snd ℝ ℝ E)).trans ((mul_le_of_le_one_right (norm_nonneg A)
      (ContinuousLinearMap.norm_snd_le ..)).trans
      (le_mul_of_one_le_right (norm_nonneg A) hM))
  · exact (A.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg A))

theorem spectralRemote_time_linear_jet (A : E →L[ℝ] F) (x : ℝ × E)
    (M : ℝ) (hM : 1 ≤ M) (hx : ‖x.2‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ × E => Real.exp (2*y.1) • A y.2) x‖ ≤
      ((∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*2^i)*‖A‖*M)*Real.exp (2*x.1) := by
  have he : ContDiff ℝ ∞ (fun y : ℝ × E => Real.exp (2*y.1)) := by fun_prop
  have ha : ContDiff ℝ ∞ (fun y : ℝ × E => A y.2) := A.contDiff.comp contDiff_snd
  apply (norm_iteratedFDeriv_smul_le he ha x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ((k.choose i : ℝ)*2^i*‖A‖*M)*Real.exp (2*x.1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := mul_le_mul (spectralRemote_time_exp_jet x i)
        (spectralRemote_state_linear_jet A x M hM hx (k-i))
        (norm_nonneg _) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (k.choose i) : (0 : ℝ) ≤ _)
      first | (convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))
    _ = _ := by simp only [Finset.sum_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorField
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform fixed-order derivatives of the true exterior ODE field on a
subunit position ball with bounded velocity. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

private theorem field_split (nu : ℂ) (n : ℕ) :
    Function.uncurry (radialExteriorODEField nu n) = fun x : ℝ × (ℂ × ℂ) =>
      Real.exp (2*x.1) • spectralRemoteExteriorSkew x.2 +
        radialExteriorErrorMatrix nu x.2 +
        (ContinuousLinearMap.inr ℝ ℂ ℂ) (oddPowerNonlinearity n x.2.1) := by
  funext x
  rw [Function.uncurry_apply_pair,radialExteriorODEField_split]
  congr 2
  apply Prod.ext
  · simp [spectralRemoteExteriorSkew]
  · change -Complex.I*(Real.exp (2*x.1)/2 : ℝ)*x.2.2 =
      (Real.exp (2*x.1) : ℂ)*((-Complex.I/2)*x.2.2)
    push_cast
    ring

private theorem odd_jet (n k : ℕ) (x : ℝ × (ℂ × ℂ))
    (h : ‖iteratedFDeriv ℝ k (oddPowerNonlinearity n) x.2.1‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ × (ℂ × ℂ) =>
      (ContinuousLinearMap.inr ℝ ℂ ℂ) (oddPowerNonlinearity n y.2.1)) x‖ ≤ 1 := by
  let R : (ℝ × (ℂ × ℂ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
  have hR : ‖R‖ ≤ 1 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).opNorm_comp_le _).trans
      ((mul_le_mul (ContinuousLinearMap.norm_fst_le ..)
        (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hN : ContDiff ℝ ∞ (oddPowerNonlinearity n) :=
    (contDiff_oddPowerNonlinearity n).of_le le_top
  have hh := (ContinuousLinearMap.inr ℝ ℂ ℂ).norm_iteratedFDeriv_comp_left (x := x)
    (hN.comp R.contDiff).contDiffAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  have hJ : ‖ContinuousLinearMap.inr ℝ ℂ ℂ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
  have hr := (spectralRemote_right_jet R hR _ hN x k).trans h
  apply hh.trans
  exact (mul_le_mul hJ hr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem field_jet_bound (nu : ℂ) (n k : ℕ) (x : ℝ × (ℂ × ℂ))
    (M U : ℝ) (hM : 1 ≤ M) (hU : 0 ≤ U) (hx : ‖x.2‖ ≤ M) (ht : 0 ≤ x.1)
    (hA : ‖radialExteriorErrorMatrix nu‖ ≤ U)
    (hN : ‖iteratedFDeriv ℝ k (oddPowerNonlinearity n) x.2.1‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (Function.uncurry (radialExteriorODEField nu n)) x‖ ≤
      (((∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*2^i)*
        ‖spectralRemoteExteriorSkew‖*M)+U*M+1)*Real.exp (2*x.1) := by
  have he : ContDiff ℝ ∞ (fun y : ℝ × (ℂ × ℂ) =>
      Real.exp (2*y.1) • spectralRemoteExteriorSkew y.2) := by fun_prop
  have ha : ContDiff ℝ ∞ (fun y : ℝ × (ℂ × ℂ) => radialExteriorErrorMatrix nu y.2) := by
    fun_prop
  have hn : ContDiff ℝ ∞ (fun y : ℝ × (ℂ × ℂ) =>
      (ContinuousLinearMap.inr ℝ ℂ ℂ) (oddPowerNonlinearity n y.2.1)) := by
    exact (ContinuousLinearMap.inr ℝ ℂ ℂ).contDiff.comp
      (((contDiff_oddPowerNonlinearity n).of_le (show (∞ : ℕ∞ω) ≤ ⊤ from le_top)).comp
        (contDiff_snd.fst))
  rw [field_split,fun_iteratedFDeriv_add_apply ((he.add ha).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (hn.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    fun_iteratedFDeriv_add_apply (he.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (ha.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  have hl := (spectralRemote_state_linear_jet (radialExteriorErrorMatrix nu) x M hM hx k).trans
    (mul_le_mul_of_nonneg_right hA (by linarith))
  have hnl := odd_jet n k x hN
  have hexp : 1 ≤ Real.exp (2*x.1) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ (‖iteratedFDeriv ℝ k (fun y : ℝ × (ℂ × ℂ) =>
          Real.exp (2*y.1) • spectralRemoteExteriorSkew y.2) x‖ +
        ‖iteratedFDeriv ℝ k (fun y : ℝ × (ℂ × ℂ) => radialExteriorErrorMatrix nu y.2) x‖) +
        ‖iteratedFDeriv ℝ k (fun y : ℝ × (ℂ × ℂ) =>
          (ContinuousLinearMap.inr ℝ ℂ ℂ) (oddPowerNonlinearity n y.2.1)) x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (((∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*2^i)*
        ‖spectralRemoteExteriorSkew‖*M)*Real.exp (2*x.1)+U*M)+1 :=
      add_le_add (add_le_add (spectralRemote_time_linear_jet _ x M hM hx k) hl) hnl
    _ ≤ _ := by nlinarith [mul_nonneg hU (show 0 ≤ M by linarith)]

theorem spectralRemote_exterior_field_jets (nu : ℕ → ℂ) (nu0 : ℂ)
    (hnu : Tendsto nu atTop (𝓝 nu0)) (Z : ℕ → ℝ → ℂ × ℂ)
    (L rho M : ℝ) (hL : 0 ≤ L) (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hM : 1 ≤ M)
    (hZ : ∀ᶠ n in atTop, ∀ t ∈ Ioi L, ‖Z n t‖ ≤ M ∧ ‖(Z n t).1‖ ≤ rho) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi L, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (Function.uncurry (radialExteriorODEField (nu n) n)) (t,Z n t)‖ ≤
        C*Real.exp (2*t) := by
  have hm : Tendsto (fun n => radialExteriorMatrixBound (nu n)) atTop
      (𝓝 (radialExteriorMatrixBound nu0)) := by
    have hc : Continuous radialExteriorMatrixBound := by unfold radialExteriorMatrixBound; fun_prop
    exact hc.continuousAt.tendsto.comp hnu
  let U := radialExteriorMatrixBound nu0+1
  have hU : 0 ≤ U := by dsimp only [U] <;> linarith [radialExteriorMatrixBound_pos nu0]
  have hAb : ∀ᶠ n in atTop, ‖radialExteriorErrorMatrix (nu n)‖ ≤ U := by
    filter_upwards [hm.eventually (gt_mem_nhds (show radialExteriorMatrixBound nu0 < U from by dsimp only [U] <;> linarith))] with n hn
    exact (ContinuousLinearMap.opNorm_le_bound _ (radialExteriorMatrixBound_pos _).le
      (radialExteriorErrorMatrix_norm _)).trans hn.le
  intro k
  let B := fun i : ℕ => ((∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)*2^j)*
      ‖spectralRemoteExteriorSkew‖*M)+U*M+1
  have hB : ∀ i, 0 ≤ B i := by intro i; dsimp only [B] <;> positivity
  refine ⟨∑ i ∈ Finset.range (k+1), B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  have hNs : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ z : ℂ, ‖z‖ ≤ rho →
      ‖iteratedFDeriv ℝ i (oddPowerNonlinearity n) z‖ ≤ 1 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact (homogeneous_oddPower_derivatives_subunit i rho hrho hrho1 1 (by norm_num)).mono
      (fun n hn z hz => (hn z hz).le)
  filter_upwards [hZ,hAb,hNs] with n hn hAn hNn
  intro t ht i hi
  have him : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  have hb := field_jet_bound (nu n) n i (t,Z n t) M U hM hU (hn t ht).1
    (hL.trans ht.le) hAn (hNn i him _ (hn t ht).2)
  exact hb.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hB j) him) (Real.exp_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteUniformInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform interpolation of arbitrary-order exterior expansions. A common
coarse growth bound upgrades the value remainder to every fixed derivative. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_uniform_expansion_derivatives
    (F : ℕ → ℝ → ℂ) (P : ℕ → ℕ → ℝ → ℂ) (L : ℝ)
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) (Ioi L))
    (hP : ∀ n j, ContDiff ℝ ∞ (P n j))
    (hgrowth : ∀ k : ℕ, ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t, T ≤ t → ‖iteratedDeriv k (F n) t‖ ≤ B*Real.exp (C*t))
    (hpoly : ∀ j k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      ∀ t, 0 ≤ t → ‖iteratedDeriv k (P n j) t‖ ≤ D)
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      ∀ t, T ≤ t → ‖F n t-P n j t‖ ≤ A*Real.exp (-(2*(j : ℝ))*t)) :
    ∀ k : ℕ, ∀ R : ℝ, 0 ≤ R → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ᶠ n in atTop, ∀ t, T ≤ t →
        ‖iteratedDeriv k (fun s => F n s-P n j s) t‖ ≤ A*Real.exp (-R*t) := by
  intro k
  induction k with
  | zero =>
      intro R hR J
      obtain ⟨K,hK⟩ := exists_nat_gt R
      obtain ⟨j,hj,A,T,hA,hb⟩ := happrox (max J K)
      refine ⟨j,(le_max_left J K).trans hj,A,max T 0,hA,?_⟩
      filter_upwards [hb] with n hn
      intro t ht
      have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
      have hjR : R ≤ 2*(j : ℝ) := by
        have hKj : (K : ℝ) ≤ j := by exact_mod_cast (le_max_right J K).trans hj
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      exact (hn t ((le_max_left T 0).trans ht)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA)
  | succ k ih =>
      intro R hR J
      obtain ⟨C,B,Tg,hC,hB,hgrow⟩ := hgrowth (k+2)
      obtain ⟨j,hj,A,Ta,hA,hap⟩ := ih (2*R+C) (by positivity) J
      obtain ⟨D,hD,hpb⟩ := hpoly j (k+2)
      let T := max (L+1) (max Ta (max Tg 0))
      have hTL : L < T := lt_of_lt_of_le (by linarith : L < L+1) (le_max_left _ _)
      have hTa : Ta ≤ T := (le_max_left Ta _).trans (le_max_right _ _)
      have hTg : Tg ≤ T := (le_max_left Tg 0).trans
        ((le_max_right Ta _).trans (le_max_right _ _))
      have hT0 : 0 ≤ T := (le_max_right Tg 0).trans
        ((le_max_right Ta _).trans (le_max_right _ _))
      refine ⟨j,hj,2*A+(B+D)*Real.exp C,T,by positivity,?_⟩
      filter_upwards [hF,hap,hgrow,hpb] with n hFn hapn hgn hpn
      let H := fun s => F n s-P n j s
      have hH : ContDiffOn ℝ ∞ H (Ioi L) := hFn.sub (hP n j).contDiffOn
      have hkH := radial_contDiffOn_iteratedDeriv H L hH k
      have hsmall : ∀ t, T ≤ t → ‖iteratedDeriv k H t‖ ≤ A*Real.exp (-(2*R+C)*t) :=
        fun t ht => hapn t (hTa.trans ht)
      have hsecond : ∀ t, T ≤ t →
          ‖deriv (deriv (iteratedDeriv k H)) t‖ ≤ (B+D)*Real.exp (C*t) := by
        intro t ht
        have hLt : L < t := hTL.trans_le ht
        have ht0 : 0 ≤ t := hT0.trans ht
        have hf : ContDiffAt ℝ (k+2) (F n) t :=
          ((hFn t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        have hp : ContDiffAt ℝ (k+2) (P n j) t := (hP n j).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        have hd : deriv (deriv (iteratedDeriv k H)) = iteratedDeriv (k+2) H := by
          rw [show k+2=(k+1)+1 by omega,iteratedDeriv_succ,iteratedDeriv_succ]
        rw [hd]
        change ‖iteratedDeriv (k+2) (F n-P n j) t‖ ≤ _
        rw [iteratedDeriv_sub hf hp]
        calc
          _ ≤ ‖iteratedDeriv (k+2) (F n) t‖+‖iteratedDeriv (k+2) (P n j) t‖ := norm_sub_le _ _
          _ ≤ B*Real.exp (C*t)+D := add_le_add (hgn t (hTg.trans ht)) (hpn t ht0)
          _ ≤ B*Real.exp (C*t)+D*Real.exp (C*t) :=
            add_le_add le_rfl (le_mul_of_one_le_right hD
              (Real.one_le_exp_iff.mpr (mul_nonneg hC ht0)))
          _ = _ := by ring
      intro t ht
      have hdf : ∀ s, T ≤ s → DifferentiableAt ℝ (iteratedDeriv k H) s := by
        intro s hs
        exact ((hkH s (hTL.trans_le hs)).contDiffAt (Ioi_mem_nhds (hTL.trans_le hs))).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      have hddf : ∀ s, T ≤ s → DifferentiableAt ℝ (deriv (iteratedDeriv k H)) s := by
        intro s hs
        exact (((hkH.deriv_of_isOpen (m := ∞) isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) s (hTL.trans_le hs)).contDiffAt
          (Ioi_mem_nhds (hTL.trans_le hs))).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      simpa only [iteratedDeriv_succ] using radial_derivative_exp_interpolation
        (iteratedDeriv k H) T A (B+D) C R t hA (add_nonneg hB hD) hC hR ht
        (hT0.trans ht) hdf hddf hsmall hsecond

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePolynomialJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform bounds for fixed derivatives of the convergent finite
polynomial approximations to the exterior profile. -/

open Polynomial Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_polynomial_euler_coeff (P : ℂ[X]) (k i : ℕ) :
    ((radialPolynomialEuler^[k]) P).coeff i = (-2*(i : ℂ))^k*P.coeff i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply',radialPolynomialEuler_coeff,ih,pow_succ]
      ring

theorem spectralRemote_polynomial_euler_degree (P : ℂ[X]) (d k : ℕ) (hP : P.natDegree ≤ d) :
    ((radialPolynomialEuler^[k]) P).natDegree ≤ d := by
  induction k with
  | zero => exact hP
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact radialPolynomialEuler_degree _ d ih

theorem spectralRemote_polynomial_jet_bound (P : ℕ → ℂ[X]) (Q : ℂ[X]) (d k : ℕ)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hP : ∀ i, i ≤ d → Tendsto (fun n => (P n).coeff i) atTop (𝓝 (Q.coeff i))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ t, 0 ≤ t →
      ‖iteratedDeriv k (radialExteriorPolynomialFunction (P n)) t‖ ≤ D := by
  have hu := radialPolynomialFunction_uniform_limit
    (fun n => (radialPolynomialEuler^[k]) (P n)) ((radialPolynomialEuler^[k]) Q) d
    (hdeg.mono (fun n hn => spectralRemote_polynomial_euler_degree (P n) d k hn))
    (spectralRemote_polynomial_euler_degree Q d k hQ)
    (fun i hi => by
      simpa only [spectralRemote_polynomial_euler_coeff] using (hP i hi).const_mul ((-2*(i : ℂ))^k))
  obtain ⟨D,hD,hDb⟩ := radialExteriorPolynomial_deriv_bounded Q k
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)] with n hn
  intro t ht
  have hh := hn t ht
  rw [← iteratedDeriv_radialExteriorPolynomial,← iteratedDeriv_radialExteriorPolynomial] at hh
  calc
    _ ≤ dist (iteratedDeriv k (radialExteriorPolynomialFunction (P n)) t)
        (iteratedDeriv k (radialExteriorPolynomialFunction Q) t)+
        ‖iteratedDeriv k (radialExteriorPolynomialFunction Q) t‖ := by
      rw [dist_eq_norm]
      simpa only [sub_add_cancel] using norm_add_le
        (iteratedDeriv k (radialExteriorPolynomialFunction (P n)) t-
          iteratedDeriv k (radialExteriorPolynomialFunction Q) t)
        (iteratedDeriv k (radialExteriorPolynomialFunction Q) t)
    _ ≤ 1+D := add_le_add (by simpa only [dist_comm] using hh.le) (hDb t ht)
    _ = D+1 := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual canonical exterior expansions yield uniform logarithmic
symbols once their coarse ODE derivative bounds have been supplied. -/

open Set Filter Topology Polynomial
open scoped ContDiff BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralRemote_exterior_uniform_approximation
    (nu a : ℕ → ℂ) (nu0 a0 : ℂ) (hnu : Tendsto nu atTop (𝓝 nu0))
    (ha : Tendsto a atTop (𝓝 a0)) (delta L : ℝ) (hd : 0 < delta)
    (ha0 : ‖a0‖+2*delta < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (nu n) n (a n) L) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t, T ≤ t →
      ‖(radialExteriorCanonical (nu n) n (a n) L t).1-
        radialExteriorPolynomialFunction (radialExteriorExpansion (nu n) n (a n) j) t‖ ≤
          A*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (radialExteriorMatrixBound nu0)
  let j := max J k+1
  have hJ : J ≤ j := (le_max_left J k).trans (Nat.le_succ _)
  have hj : radialExteriorMatrixBound nu0 < 2*(j : ℝ) := by
    have hkj : k ≤ j := (le_max_right J k).trans (Nat.le_succ _)
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨T,A,_,_,hA,v,w,_,hv,hb⟩ :=
    radialExteriorCanonical_uniform_remainder nu a nu0 a0 hnu ha delta L hd ha0 hX j hj
  refine ⟨j,hJ,A,T,hA,?_⟩
  filter_upwards [hb] with n hn
  intro t ht
  have he := (hn t ht).2.2
  have hdiff : (radialExteriorCanonical (nu n) n (a n) L t).1-
      radialExteriorPolynomialFunction (radialExteriorExpansion (nu n) n (a n) j) t =
      (radialExteriorUnweight (2*(j : ℝ)) (v n) t).1 := by
    rw [he]
    simp only [Prod.fst_add,radialPolynomialJet,add_sub_cancel_left]
  rw [hdiff]
  exact (norm_fst_le _).trans ((radialExteriorUnweight_norm _ t (v n) A
    ((v n).norm_coe_le_norm t |>.trans (hv n))).trans_eq (mul_comm _ _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorState
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A common bounded tail for the position and velocity of the actual
canonical exterior profiles. -/

open Set Filter Topology Polynomial
namespace DefocusingNLS

theorem spectralRemote_exterior_state_bound
    (nu a : ℕ → ℂ) (nu0 a0 : ℂ) (hnu : Tendsto nu atTop (𝓝 nu0))
    (ha : Tendsto a atTop (𝓝 a0)) (delta L : ℝ) (hd : 0 < delta)
    (ha0 : ‖a0‖+2*delta < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (nu n) n (a n) L) :
    ∃ T M : ℝ, 0 ≤ T ∧ L ≤ T ∧ 1 ≤ M ∧ ∀ᶠ n in atTop, ∀ t, T ≤ t →
      ‖radialExteriorCanonical (nu n) n (a n) L t‖ ≤ M ∧
      ‖(radialExteriorCanonical (nu n) n (a n) L t).1‖ ≤ ‖a0‖+delta := by
  obtain ⟨j,hj⟩ := exists_nat_gt (radialExteriorMatrixBound nu0)
  have hj' : radialExteriorMatrixBound nu0 < 2*(j : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨T,C,hT,hLT,hC,v,w,_,hv,hb⟩ :=
    radialExteriorCanonical_uniform_remainder nu a nu0 a0 hnu ha delta L hd ha0 hX j hj'
  let P := fun n => radialExteriorExpansion (nu n) n (a n) j
  let Q := radialFreeExpansion nu0 a0 j
  have hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ j :=
    Eventually.of_forall (fun n => radialExteriorExpansion_degree _ _ _ _)
  have hc : ∀ i, i ≤ j → Tendsto (fun n => (P n).coeff i) atTop (𝓝 (Q.coeff i)) :=
    fun i _ => radialExteriorExpansion_coefficient_limit nu a nu0 a0 hnu ha (by linarith) j i
  obtain ⟨D0,hD0,h0⟩ := spectralRemote_polynomial_jet_bound P Q j 0 hdeg
    (radialFreeExpansion_degree _ _ _) hc
  obtain ⟨D1,hD1,h1⟩ := spectralRemote_polynomial_jet_bound P Q j 1 hdeg
    (radialFreeExpansion_degree _ _ _) hc
  refine ⟨T,max (D0+D1+C) 1,hT,hLT,le_max_right _ _,?_⟩
  filter_upwards [hb,h0,h1] with n hn h0n h1n
  intro t ht
  refine ⟨?_,(hn t ht).1⟩
  have htp : 0 ≤ t := hT.trans ht
  have hp : ‖radialPolynomialJet (P n) t‖ ≤ D0+D1 := by
    change max ‖radialExteriorPolynomialFunction (P n) t‖
      ‖radialExteriorPolynomialFunction (radialPolynomialEuler (P n)) t‖ ≤ _
    apply max_le
    · exact (h0n t htp).trans (le_add_of_nonneg_right hD1)
    · have he : iteratedDeriv 1 (radialExteriorPolynomialFunction (P n)) t =
          radialExteriorPolynomialFunction (radialPolynomialEuler (P n)) t := by
        rw [iteratedDeriv_radialExteriorPolynomial]
        rfl
      rw [← he]
      exact (h1n t htp).trans (le_add_of_nonneg_left hD0)
  have hu : ‖radialExteriorUnweight (2*(j : ℝ)) (v n) t‖ ≤ C := by
    apply (radialExteriorUnweight_norm _ t (v n) C
      ((v n).norm_coe_le_norm t |>.trans (hv n))).trans
    apply mul_le_of_le_one_left hC
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) htp)
  rw [(hn t ht).2.2]
  exact ((norm_add_le _ _).trans (add_le_add hp hu)).trans (le_max_left _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteODEJetGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform coarse derivative growth for the exterior ODE. Bounds on each
fixed derivative of its field suffice, independently of polynomial degree. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

private theorem time_pair_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → E) (L t : ℝ) (hZ : ContDiffOn ℝ ∞ Z (Ioi L)) (ht : L < t) (i : ℕ) :
    iteratedDeriv i (fun s => (s,Z s)) t = (iteratedDeriv i id t,iteratedDeriv i Z t) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_prodMk (f := fun s : ℝ => s) contDiffAt_id
    ((hZ t ht).contDiffAt (Ioi_mem_nhds ht)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (i : ℕ∞ω) ≤ ∞)]
  rfl

theorem spectralRemote_ode_jet_growth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (F : ℕ → ℝ × E → E) (Z : ℕ → ℝ → E)
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hZ : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Z n) (Ioi L))
    (hode : ∀ᶠ n in atTop, ∀ t ∈ Ioi L, HasDerivAt (Z n) (F n (t,Z n t)) t)
    (hbase : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi L, ‖Z n t‖ ≤ M)
    (hfield : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi L,
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (F n) (t,Z n t)‖ ≤ M*Real.exp (2*t)) :
    ∀ k : ℕ, ∃ C D : ℝ, 0 ≤ C ∧ 1 ≤ D ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Ioi (max L 0), ∀ i ≤ k, ‖iteratedDeriv i (Z n) t‖ ≤ D*Real.exp (C*t) := by
  intro k
  induction k with
  | zero =>
      obtain ⟨M,hM,hb⟩ := hbase
      refine ⟨0,max M 1,le_rfl,le_max_right _ _,?_⟩
      filter_upwards [hb] with n hn
      intro t ht i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      simpa only [iteratedDeriv_zero,zero_mul,Real.exp_zero,mul_one] using
        (hn t ((le_max_left L 0).trans_lt ht)).trans (le_max_left M 1)
  | succ k ih =>
      obtain ⟨C,D,hC,hD,hb⟩ := ih
      obtain ⟨M,hM,hMf⟩ := hfield k
      let C' := C+2+(k : ℝ)*C
      let A := (k.factorial : ℝ)*M*D^k
      let D' := max D A
      have hC' : 0 ≤ C' := by dsimp only [C'] <;> positivity
      have hCC : C ≤ C' := by
        dsimp only [C']
        linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hC]
      have hDC : 1 ≤ D' := hD.trans (le_max_left _ _)
      refine ⟨C',D',hC',hDC,?_⟩
      filter_upwards [hb,hMf,hZ,hode] with n hn hMn hZn hOn
      intro t ht i hi
      have hLt : L < t := (le_max_left L 0).trans_lt ht
      have ht0 : 0 ≤ t := (le_max_right L 0).trans ht.le
      by_cases hik : i ≤ k
      · calc
          _ ≤ D*Real.exp (C*t) := hn t ht i hik
          _ ≤ D'*Real.exp (C'*t) := mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC ht0))
            (Real.exp_pos _).le (by dsimp only [D'] <;> positivity)
      · have hi' : i = k+1 := by omega
        subst i
        have heq : EqOn (deriv (Z n)) (fun s => F n (s,Z n s)) (Ioi L) :=
          fun s hs => (hOn s hs).deriv
        rw [iteratedDeriv_succ',heq.iteratedDeriv_of_isOpen isOpen_Ioi k hLt]
        have hp : ContDiffOn ℝ ∞ (fun s => (s,Z n s)) (Ioi L) := contDiffOn_id.prodMk hZn
        have hinner : ∀ j, 1 ≤ j → j ≤ k →
            ‖iteratedDeriv j (fun s => (s,Z n s)) t‖ ≤ D*Real.exp (C*t) := by
          intro j hj hjk
          rw [time_pair_derivative (Z n) L t hZn hLt j,Prod.norm_def]
          have hj0 : j ≠ 0 := by omega
          have hid : ‖iteratedDeriv j (id : ℝ → ℝ) t‖ ≤ 1 := by
            by_cases hj1 : j = 1 <;> simp [iteratedDeriv_id,hj0,hj1]
          apply max_le
          · exact hid.trans (one_le_mul_of_one_le_of_one_le hD
              (Real.one_le_exp_iff.mpr (mul_nonneg hC ht0)))
          · exact hn t ht j hjk
        have hc := spectralRemote_composition_growth (fun s => (s,Z n s)) (F n) L t C D
          (M*Real.exp (2*t)) k hp (hF n) hLt ht0 hC hD (hMn t hLt) hinner
        have hbound : ‖iteratedDeriv k (fun s => F n (s,Z n s)) t‖ ≤
            A*Real.exp ((2+(k : ℝ)*C)*t) := by
          apply hc.trans_eq
          dsimp only [A]
          rw [add_mul,Real.exp_add]
          ring
        exact hbound.trans (mul_le_mul (le_max_right D A)
          (Real.exp_le_exp.mpr (by dsimp only [C'] <;> nlinarith))
          (Real.exp_pos _).le (by dsimp only [D'] <;> positivity))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coarse derivative growth and then all uniform logarithmic jets for the
actual canonical nonlinear exterior profile. No derivative bounds are assumed. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_exterior_uniform_growth
    (nu a : ℕ → ℂ) (nu0 a0 : ℂ) (hnu : Tendsto nu atTop (𝓝 nu0))
    (ha : Tendsto a atTop (𝓝 a0)) (delta L : ℝ) (hd : 0 < delta)
    (ha0 : ‖a0‖+2*delta < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (nu n) n (a n) L) :
    ∀ k : ℕ, ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t, T ≤ t → ‖iteratedDeriv k (fun s => (radialExteriorCanonical (nu n) n (a n) L s).1) t‖ ≤
        B*Real.exp (C*t) := by
  let Z := fun n => radialExteriorCanonical (nu n) n (a n) L
  obtain ⟨T,M,hT,hLT,hM,hb⟩ :=
    spectralRemote_exterior_state_bound nu a nu0 a0 hnu ha delta L hd ha0 hX
  have hode : ∀ᶠ n in atTop, ∀ t ∈ Ioi T,
      HasDerivAt (Z n) (radialExteriorODEField (nu n) n t (Z n t)) t := by
    filter_upwards [hX] with n hn
    intro t ht
    exact ((radialExteriorCanonical_spec hn).2.2 t (hLT.trans ht.le)).2
  have hsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Z n) (Ioi T) := by
    filter_upwards [hode] with n hn
    exact radialExteriorODE_solution_contDiffOn _ _ _ _ hn
  have hbase : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi T, ‖Z n t‖ ≤ K :=
    ⟨M,by linarith,hb.mono (fun n hn t ht => (hn t ht.le).1)⟩
  have hfield := spectralRemote_exterior_field_jets nu nu0 hnu Z T (‖a0‖+delta) M hT
    (by positivity) (by linarith) hM (hb.mono (fun n hn t ht => hn t ht.le))
  have hg := spectralRemote_ode_jet_growth T
    (fun n => Function.uncurry (radialExteriorODEField (nu n) n)) Z
    (fun n => radialExteriorODEField_contDiff _ _) hsm hode hbase hfield
  intro k
  obtain ⟨C,D,hC,hD,hgk⟩ := hg k
  refine ⟨C,D,max T 0+1,hC,by linarith,?_⟩
  filter_upwards [hgk,hsm] with n hn hsn
  intro t ht
  have hTt : T < t := lt_of_le_of_lt (le_max_left _ _) (by linarith : max T 0 < t)
  have hh := (ContinuousLinearMap.fst ℝ ℂ ℂ).norm_iteratedFDeriv_comp_left (x := t)
    ((hsn t hTt).contDiffAt (Ioi_mem_nhds hTt)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ContinuousLinearMap.norm_fst,one_mul] at hh
  exact hh.trans (hn t (by change max T 0 < t; linarith) k le_rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform exterior jets above a fixed order-dependent radius, before
restricting to any chosen sequence of remote endpoints. -/

open Set Filter Topology Polynomial
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_exterior_eventual_jets
    (nu a : ℕ → ℂ) (nu0 a0 : ℂ) (hnu : Tendsto nu atTop (𝓝 nu0))
    (ha : Tendsto a atTop (𝓝 a0)) (delta L : ℝ) (hd : 0 < delta)
    (ha0 : ‖a0‖+2*delta < 1)
    (hX : ∀ᶠ n in atTop, HasRadialExterior (nu n) n (a n) L) :
    ∀ k : ℕ, ∃ B T : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => (radialExteriorCanonical (nu n) n (a n) L s).1) t‖ ≤ B := by
  let F := fun n t => (radialExteriorCanonical (nu n) n (a n) L t).1
  let P := fun n j => radialExteriorPolynomialFunction (radialExteriorExpansion (nu n) n (a n) j)
  have hF : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (F n) (Ioi L) := by
    filter_upwards [hX] with n hn
    exact radialExteriorODE_position_contDiffOn _ _ _ L
      (fun t ht => ((radialExteriorCanonical_spec hn).2.2 t ht.le).2)
  have hP : ∀ n j, ContDiff ℝ ∞ (P n j) := fun _ _ => radialPolynomialFunction_contDiff _
  have hp : ∀ j k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      ∀ t, 0 ≤ t → ‖iteratedDeriv k (P n j) t‖ ≤ D := by
    intro j k
    exact spectralRemote_polynomial_jet_bound _ (radialFreeExpansion nu0 a0 j) j k
      (Eventually.of_forall (fun _ => radialExteriorExpansion_degree _ _ _ _))
      (radialFreeExpansion_degree _ _ _) (fun i _ =>
        radialExteriorExpansion_coefficient_limit nu a nu0 a0 hnu ha (by linarith) j i)
  intro k
  obtain ⟨j,_,A,T,hA,hb⟩ := spectralRemote_uniform_expansion_derivatives F P L hF hP
    (spectralRemote_exterior_uniform_growth nu a nu0 a0 hnu ha delta L hd ha0 hX)
    hp (spectralRemote_exterior_uniform_approximation nu a nu0 a0 hnu ha delta L hd ha0 hX)
    k 0 le_rfl 0
  obtain ⟨D,hD,hpD⟩ := hp j k
  refine ⟨A+D,max T (max L 0)+1,add_nonneg hA hD,?_⟩
  filter_upwards [hF,hb,hpD] with n hFn hbn hpn
  intro t ht
  have hTt : T ≤ t := (le_max_left T _).trans (by linarith)
  have hLt : L < t := lt_of_le_of_lt ((le_max_left L 0).trans (le_max_right T _)) (by linarith)
  have ht0 : 0 ≤ t := ((le_max_right L 0).trans (le_max_right T _)).trans (by linarith)
  have hf := ((hFn t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  have hpol := (hP n j).contDiffAt (x := t) |>.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  have he : iteratedDeriv k (F n) t = iteratedDeriv k (fun s => F n s-P n j s) t+
      iteratedDeriv k (P n j) t := by
    rw [iteratedDeriv_fun_sub hf hpol]
    abel
  have hh := hbn t hTt
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one] at hh
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hh (hpn t ht0))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteExteriorSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform profile symbols remain valid for arbitrary cofinal powers and
independently chosen escaping endpoints. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_exterior_subsequence_symbol
    (s : ℕ → ℕ) (hs : StrictMono s) (nu a : ℕ → ℂ) (q0 a0 : ℂ)
    (hq0 : -1 < q0.re) (hnu : Tendsto nu atTop (𝓝 (-2*q0)))
    (ha : Tendsto a atTop (𝓝 a0)) (delta rho L : ℝ)
    (hd : 0 < delta) (hdm : delta < ‖a0‖) (ha0 : ‖a0‖+2*delta < 1) (hrho : rho < 1)
    (hupper : ∀ t, L ≤ t → ‖(radialFreeSlowJet q0 a0 t).1‖+2*delta ≤ rho)
    (hlower : ∀ t, L ≤ t → delta < ‖(radialFreeSlowJet q0 a0 t).1‖)
    (S : ℕ → ℝ) (hS : Tendsto S atTop atTop) :
    HasUniformLogJetBound S 0 (fun i t => (radialExteriorCanonical (nu i) (s i) (a i) L t).1) ∧
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ i in atTop, ∀ t ∈ Ioi (S i),
      ‖(radialExteriorCanonical (nu i) (s i) (a i) L t).1‖ ≤ r := by
  let nuE := radialParameterExtension s nu (-2*q0)
  let aE := radialParameterExtension s a a0
  have hnuE := radialParameterExtension_tendsto s hs nu (-2*q0) hnu
  have haE := radialParameterExtension_tendsto s hs a a0 ha
  have hXE : ∀ᶠ n in atTop, HasRadialExterior (nuE n) n (aE n) L :=
    (radialExteriorCanonical_H_limit nuE aE q0 a0 hq0 hnuE haE delta rho L
      hd hdm ha0 hrho hupper hlower).1
  have hX : ∀ᶠ i in atTop, HasRadialExterior (nu i) (s i) (a i) L := by
    simpa only [nuE,aE,radialParameterExtension_apply s hs] using hs.tendsto_atTop.eventually hXE
  constructor
  · refine ⟨?_,?_⟩
    · filter_upwards [hX,hS.eventually (eventually_ge_atTop L)] with i hi hSi
      exact (radialExteriorODE_position_contDiffOn _ _ _ L
        (fun t ht => ((radialExteriorCanonical_spec hi).2.2 t ht.le).2)).mono (Ioi_subset_Ioi hSi)
    · intro k
      obtain ⟨B,T,hB,hb⟩ := spectralRemote_exterior_eventual_jets nuE aE (-2*q0) a0 hnuE haE
        delta L hd ha0 hXE k
      have hbi : ∀ᶠ i in atTop, ∀ t, T ≤ t →
          ‖iteratedDeriv k (fun u => (radialExteriorCanonical (nu i) (s i) (a i) L u).1) t‖ ≤ B := by
        simpa only [nuE,aE,radialParameterExtension_apply s hs] using hs.tendsto_atTop.eventually hb
      refine ⟨B,hB,?_⟩
      filter_upwards [hbi,hS.eventually (eventually_ge_atTop T)] with i hi hSi
      intro t ht
      simpa only [zero_mul,Real.exp_zero,mul_one] using hi t (hSi.trans ht.le)
  · obtain ⟨T,M,_,_,_,hb⟩ := spectralRemote_exterior_state_bound nuE aE (-2*q0) a0 hnuE haE
      delta L hd ha0 hXE
    refine ⟨‖a0‖+delta,by positivity,by linarith,?_⟩
    have hbi : ∀ᶠ i in atTop, ∀ t, T ≤ t →
        ‖(radialExteriorCanonical (nu i) (s i) (a i) L t).1‖ ≤ ‖a0‖+delta := by
      have hb' := hs.tendsto_atTop.eventually hb
      simpa only [nuE,aE,radialParameterExtension_apply s hs] using
        hb'.mono (fun i hi t ht => (hi t ht).2)
    filter_upwards [hbi,hS.eventually (eventually_ge_atTop T)] with i hi hSi
    intro t ht
    exact hi t (hSi.trans ht.le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIndividualSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant parameter families recover the individual tail symbol estimates.
This direction does not exchange the parameter and derivative quantifiers. -/

open Set Filter Topology
namespace DefocusingNLS

theorem HasUniformLogJetBound.to_single
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {L : ℕ → ℝ} {sigma : ℝ} {f : ℝ → A}
    (hf : HasUniformLogJetBound L sigma (fun _ => f)) : HasLogJetBound sigma f := by
  obtain ⟨n,hn⟩ := hf.smooth.exists
  refine ⟨⟨L n,hn⟩,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  obtain ⟨j,hj⟩ := hb.exists
  exact ⟨C,hC,(eventually_gt_atTop (L j)).mono (fun t ht => hj t ht)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFrameSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols of the physical leading eigenvector frame and its inverse. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

private theorem part_smooth (h : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun c => spectralRemoteInitialFramePart h (c i))
      spectralRemoteRootDomain := by
  have hr (j : ℝ) : ContDiffOn ℝ ∞
      (fun c : Fin 2 → ℝ => homogeneousSpectralLocalizationRemoteRoot h j (c i))
      spectralRemoteRootDomain :=
    (spectralRemote_root_smooth h j).comp (contDiff_apply ℝ ℝ i).contDiffOn
      (fun c hc => hc i)
  exact (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (hr 1))).add
    (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk (hr (-1))))

private theorem part_continuous (h : ℝ) (i : Fin 2) :
    Continuous (fun c : Fin 2 → ℝ => spectralRemoteInitialFramePart h (c i)) := by
  have hr (j : ℝ) : Continuous
      (fun c : Fin 2 → ℝ => homogeneousSpectralLocalizationRemoteRoot h j (c i)) :=
    (spectralRemote_root_continuous h j).comp (continuous_apply i)
  exact ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).continuous.comp
      (continuous_const.prodMk (hr 1))).add
    ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).continuous.comp
        (continuous_const.prodMk (hr (-1))))

theorem spectralRemoteInitialFrame_smooth :
    ContDiffOn ℝ ∞ spectralRemoteInitialFrame spectralRemoteRootDomain :=
  ((ContinuousLinearMap.prodMapL ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn
    ((part_smooth 1 0).prodMk (part_smooth (-1) 1))

theorem spectralRemoteInitialFrame_continuous : Continuous spectralRemoteInitialFrame :=
  (ContinuousLinearMap.prodMapL ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).continuous.comp
    ((part_continuous 1 0).prodMk (part_continuous (-1) 1))

theorem spectralRemote_initial_frame_symbols
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    HasUniformLogJetBound L 0 (fun n t => spectralRemoteInitialFrame (c n t)) ∧
    HasUniformLogJetBound L 0 (fun n t => Ring.inverse (spectralRemoteInitialFrame (c n t))) := by
  let C : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1/32)
  let O : Set (Fin 2 → ℝ) := spectralRemoteRootDomain ∩
    {x | IsUnit (spectralRemoteInitialFrame x)}
  have hO : IsOpen O := spectralRemoteRootDomain_open.inter
    (Units.isOpen.preimage spectralRemoteInitialFrame_continuous)
  have hb (x : Fin 2 → ℝ) (hx : x ∈ C) (i : Fin 2) : |x i| ≤ 1/32 := by
    have hn : ‖x‖ ≤ 1/32 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    exact (show |x i| ≤ ‖x‖ from norm_le_pi_norm x i).trans hn
  have hCO : C ⊆ O := fun x hx =>
    ⟨fun i => (le_abs_self _).trans_lt ((hb x hx i).trans_lt (by norm_num)),
      spectralRemoteInitialFrame_unit x (hb x hx)⟩
  have hmem : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), c n t ∈ C := by
    filter_upwards [hsmall] with n hn
    intro t ht
    change dist (c n t) 0 ≤ 1/32
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)).mpr
      (fun i => by simpa only [Real.norm_eq_abs] using hn t ht i)
  have hp := spectralRemoteInitialFrame_smooth.mono (show O ⊆ spectralRemoteRootDomain from inter_subset_left)
  have hi : ContDiffOn ℝ ∞ (fun x => Ring.inverse (spectralRemoteInitialFrame x)) O := by
    intro x hx
    have hu := hx.2
    obtain ⟨u,he⟩ := hu
    have hii : ContDiffAt ℝ ∞ (Ring.inverse : SpectralRemoteOperator → SpectralRemoteOperator)
        (spectralRemoteInitialFrame x) := by
      rw [← he]
      exact contDiffAt_ringInverse ℝ u
    exact hii.comp_contDiffWithinAt x (hp x hx)
  exact ⟨spectralRemote_uniform_compact_comp hO (isCompact_closedBall _ _) hCO hp hc hmem,
    spectralRemote_uniform_compact_comp
      (g := fun x => Ring.inverse (spectralRemoteInitialFrame x))
      hO (isCompact_closedBall _ _) hCO hi hc hmem⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBoundedSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for the physical bounded part and the transformed remainder. -/

open Set Filter Topology
namespace DefocusingNLS
namespace HasUniformLogJetBound

theorem prodMk {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {L : ℕ → ℝ} {sigma : ℝ}
    {f : ℕ → ℝ → A} {g : ℕ → ℝ → B}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L sigma g) :
    HasUniformLogJetBound L sigma (fun n t => (f n t,g n t)) := by
  have hh := (hf.map (ContinuousLinearMap.inl ℝ A B)).add
    (hg.map (ContinuousLinearMap.inr ℝ A B))
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using hh

theorem smul_const {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    {L : ℕ → ℝ} {sigma : ℝ} {f : ℕ → ℝ → ℂ}
    (hf : HasUniformLogJetBound L sigma f) (v : A) :
    HasUniformLogJetBound L sigma (fun n t => f n t • v) :=
  hf.map (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ)

end HasUniformLogJetBound

theorem spectralRemote_bounded_operator_symbol
    {L : ℕ → ℝ} {dp dm cp cm : ℕ → ℝ → ℂ}
    (hdp : HasUniformLogJetBound L 0 dp) (hdm : HasUniformLogJetBound L 0 dm)
    (hcp : HasUniformLogJetBound L 0 cp) (hcm : HasUniformLogJetBound L 0 cm) :
    HasUniformLogJetBound L 0 (fun n t => spectralRemoteBoundedOperator
      (dp n t) (dm n t) (cp n t) (cm n t)) := by
  let A := SpectralRemoteSpace →L[ℂ] ℂ
  let V := SpectralRemoteSpace →L[ℂ] (ℂ × ℂ)
  have hplus := ((HasUniformLogJetBound.const (L := L)
    ((-12 : ℂ) • spectralRemoteVelocityPlus)).add
      (hdp.smul_const spectralRemotePositionPlus)).add (hcp.smul_const spectralRemotePositionMinus)
  have hminus := ((HasUniformLogJetBound.const (L := L)
    ((-12 : ℂ) • spectralRemoteVelocityMinus)).add
      (hdm.smul_const spectralRemotePositionMinus)).add (hcm.smul_const spectralRemotePositionPlus)
  have hp := ((HasUniformLogJetBound.const (L := L) (0 : A)).prodMk hplus).map
    (ContinuousLinearMap.prodₗᵢ ℝ : A × A ≃ₗᵢ[ℝ] V).toContinuousLinearMap
  have hm := ((HasUniformLogJetBound.const (L := L) (0 : A)).prodMk hminus).map
    (ContinuousLinearMap.prodₗᵢ ℝ : A × A ≃ₗᵢ[ℝ] V).toContinuousLinearMap
  exact (hp.prodMk hm).map
    (ContinuousLinearMap.prodₗᵢ ℝ : V × V ≃ₗᵢ[ℝ] SpectralRemoteOperator).toContinuousLinearMap

theorem spectralRemote_initial_remainder_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} {B : ℕ → ℝ → SpectralRemoteOperator}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (hB : HasUniformLogJetBound L 0 B) :
    HasUniformLogJetBound L 0 (spectralRemoteInitialRemainder c B) := by
  obtain ⟨hP,hI⟩ := spectralRemote_initial_frame_symbols hc hsmall
  have hBP : HasUniformLogJetBound L 0
      (fun n t => B n t*spectralRemoteInitialFrame (c n t)) := by
    simpa only [add_zero] using hB.mul hP
  have hh := hI.mul (hBP.sub hP.deriv)
  convert hh using 1
  all_goals first | rfl | simp [add_zero] | (funext n t; rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Physical spectral parameters and odd-power coefficient symbols give the bounded Euler remainder. -/

open Set Filter Topology
namespace DefocusingNLS
namespace HasUniformLogJetBound

theorem const_family {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {L : ℕ → ℝ} {f : ℕ → A} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ n in atTop, ‖f n‖ ≤ C) :
    HasUniformLogJetBound L 0 (fun n _ => f n) := by
  refine ⟨Eventually.of_forall (fun _ => contDiffOn_const),?_⟩
  intro k
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with n hn
  intro t ht
  by_cases hk : k = 0
  · simpa [hk] using hn
  · simpa [iteratedDeriv_const,hk] using hC

end HasUniformLogJetBound

theorem spectralRemote_physical_bounded_symbol
    {L : ℕ → ℝ} {a b sigma : ℕ → ℝ} {D C : ℕ → ℝ → ℂ}
    {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ᶠ n in atTop, |a n| ≤ M) (hb : ∀ᶠ n in atTop, |b n| ≤ M)
    (hsigma : ∀ᶠ n in atTop, |sigma n| ≤ M)
    (hD : HasUniformLogJetBound L 0 D) (hC : HasUniformLogJetBound L 0 C) :
    HasUniformLogJetBound L 0
      (fun n t => spectralRemotePhysicalBounded (a n) (b n) (sigma n) (D n t) (C n t)) := by
  have ha' : HasUniformLogJetBound L 0 (fun n _ => (a n : ℂ)) :=
    (HasUniformLogJetBound.const_family hM ha).map Complex.ofRealCLM
  have hb' : HasUniformLogJetBound L 0 (fun n _ => (b n : ℂ)) :=
    (HasUniformLogJetBound.const_family hM hb).map Complex.ofRealCLM
  have hs' : HasUniformLogJetBound L 0 (fun n _ => (sigma n : ℂ)) :=
    (HasUniformLogJetBound.const_family hM hsigma).map Complex.ofRealCLM
  have hi : HasUniformLogJetBound L 0 (fun n _ => Complex.I*((a n : ℂ)+(sigma n : ℂ))) := by
    simpa only [add_zero] using (HasUniformLogJetBound.const (L := L) Complex.I).mul (ha'.add hs')
  have hDs : HasUniformLogJetBound L 0 (fun n t => star (D n t)) :=
    hD.map Complex.conjCLE.toContinuousLinearMap
  have hCs : HasUniformLogJetBound L 0 (fun n t => star (C n t)) :=
    hC.map Complex.conjCLE.toContinuousLinearMap
  exact spectralRemote_bounded_operator_symbol ((hb'.neg.sub hi).add hD)
    ((hb'.neg.add hi).add hDs) hC hCs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small incoming coordinates give the paper's physical remote endpoint condition. -/

namespace DefocusingNLS

theorem spectralRemote_endpoint_robin
    (b eta omega E K : ℝ) (T : SpectralRemoteOperator) (z : SpectralRemoteSpace)
    (hE : 8 ≤ E) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (hcp : |omega/E^2+eta/E^4| ≤ 1/32)
    (hcm : |-omega/E^2+eta/E^4| ≤ 1/32)
    (hsmall : K/E^2 ≤ 1/6) (hT : ‖T-1‖ ≤ K/E^2)
    (hin : ‖spectralPhysicalDerivativeMap z‖ ≤ K/E^2*‖z‖) :
    let u := spectralRemoteInitialFrame (spectralRemoteEndpointCoefficient omega eta E) (T z)
    let q := spectralRemoteLiouvilleState E u
    ‖spectralPhysicalDerivativeMap q-
      homogeneousDiagonal
        (Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 b eta omega E) : ℂ))
        (-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E) : ℂ))
          (spectralPhysicalValueMap q)‖ ≤
      ((8*K+22)/E)*‖spectralPhysicalValueMap q‖ := by
  dsimp only
  let c := spectralRemoteEndpointCoefficient omega eta E
  have hc : ∀ i, |c i| ≤ 1/32 := by
    intro i
    fin_cases i
    · exact hcp
    · exact hcm
  have heps : 0 ≤ K/E^2 := div_nonneg hK (sq_nonneg E)
  have hv := spectralRemote_small_incoming_velocity c T z (K/E^2) heps hsmall hc hT hin
  simp only [c,spectralRemoteEndpointCoefficient,Matrix.cons_val_zero,Matrix.cons_val_one] at hv
  have hv' : ‖spectralPhysicalDerivativeMap (spectralRemoteInitialFrame c (T z))-
      homogeneousDiagonal
        (homogeneousSpectralLocalizationRemoteRoot 1 1 (omega/E^2+eta/E^4))
        (homogeneousSpectralLocalizationRemoteRoot (-1) 1 (-omega/E^2+eta/E^4))
        (spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z)))‖ ≤
      (8*K)/E^2*‖spectralPhysicalValueMap (spectralRemoteInitialFrame c (T z))‖ := by
    convert hv using 1
    · rfl
    · dsimp only [c,spectralRemoteEndpointCoefficient]
      ring
  exact spectralRemote_pair_robin b eta omega E (8*K)
    (spectralRemoteInitialFrame c (T z)) hE hb hb1 (mul_nonneg (by norm_num) hK) hcp hcm hv'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The near-identity reduction is an exact change of variables for the
four-coordinate differential equation. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralRemote_operator_apply (A : ℝ → SpectralRemoteOperator)
    (A' : SpectralRemoteOperator) (u : ℝ → SpectralRemoteSpace)
    (u' : SpectralRemoteSpace) (t : ℝ)
    (hA : HasDerivAt A A' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => A s (u s)) (A' (u t)+A t u') t := by
  have har := (ContinuousLinearMap.restrictScalarsL ℂ SpectralRemoteSpace SpectralRemoteSpace ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA
  simpa only [ContinuousLinearMap.coe_restrict_scalarsL',Function.comp_def,
    ContinuousLinearMap.coe_restrictScalars'] using har.clm_apply hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIntertwining
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A solution transforms through the constructed finite frame with no
additional differential or boundary hypothesis. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralRemote_intertwining_solution
    (T : ℝ → SpectralRemoteOperator) (Y : ℝ → SpectralRemoteSpace)
    (M N : SpectralRemoteOperator) (t : ℝ) (hunit : IsUnit (T t))
    (hT : HasDerivAt T (M*T t-T t*N) t)
    (hY : HasDerivAt Y (M (Y t)) t) :
    HasDerivAt (fun r => Ring.inverse (T r) (Y r))
      (N (Ring.inverse (T t) (Y t))) t := by
  let Z := fun r => Ring.inverse (T r) (Y r)
  have hi : DifferentiableAt ℝ (fun r => Ring.inverse (T r)) t :=
    (differentiableAt_inverse (𝕜 := ℝ) hunit).comp t hT.differentiableAt
  have hZ : DifferentiableAt ℝ Z t :=
    (spectralRemote_operator_apply _ _ _ _ t hi.hasDerivAt hY).differentiableAt
  have hu : ∀ᶠ r in 𝓝 t, IsUnit (T r) :=
    hT.continuousAt.eventually (Units.isOpen.mem_nhds hunit)
  have heq : (fun r => T r (Z r)) =ᶠ[𝓝 t] Y := by
    filter_upwards [hu] with r hr
    change (T r*Ring.inverse (T r)) (Y r) = Y r
    rw [Ring.mul_inverse_cancel _ hr]
    rfl
  have heqt : T t (Z t) = Y t := heq.eq_of_nhds
  have hd := spectralRemote_operator_apply _ _ _ _ t hT hZ.hasDerivAt
  have he := (hd.congr_of_eventuallyEq heq.symm).unique hY
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,heqt] at he
  have hderiv : T t (deriv Z t) = T t (N (Z t)) := by
    have hh : T t (deriv Z t) =
        M (Y t) - (M (Y t) - T t (N (Z t))) :=
      eq_sub_of_add_eq (show T t (deriv Z t) +
        (M (Y t) - T t (N (Z t))) = M (Y t) from by
          simpa only [add_comm] using he)
    simpa only [sub_sub_cancel] using hh
  have hz : deriv Z t = N (Z t) := by
    have hh := congrArg (fun v => Ring.inverse (T t) v) hderiv
    change (Ring.inverse (T t)*T t) (deriv Z t) =
      (Ring.inverse (T t)*T t) (N (Z t)) at hh
    rw [Ring.inverse_mul_cancel _ hunit] at hh
    exact hh
  exact hZ.hasDerivAt.congr_deriv hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInitialEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical leading frame transforms solutions into the actual root system. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemoteLeadingOperator_eq (c : Fin 2 → ℝ) (t : ℝ) :
    spectralRemoteLeadingOperator c t = (Real.exp t : ℂ)^2 •
      spectralRemoteMatrixOperator (Matrix.diagonal (spectralRemoteDiagonalRoot c)) := by
  rw [← spectralRemoteMatrixOperator_smul,← Matrix.diagonal_smul]
  rfl

theorem spectralRemote_initial_frame_equation
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator) (n : ℕ) (t : ℝ)
    (hc : ∀ i, |c n t i| ≤ 1/32)
    (hP : DifferentiableAt ℝ (fun s => spectralRemoteInitialFrame (c n s)) t) :
    HasDerivAt (fun s => spectralRemoteInitialFrame (c n s))
      (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t)+B n t)*
        spectralRemoteInitialFrame (c n t)-spectralRemoteInitialFrame (c n t)*
          (spectralRemoteLeadingOperator (c n t) t+spectralRemoteInitialRemainder c B n t)) t := by
  let P := spectralRemoteInitialFrame (c n t)
  have hu := spectralRemoteInitialFrame_unit (c n t) hc
  have hd := spectralRemoteInitialFrame_diagonalizes (c n t)
    (fun i => (le_abs_self _).trans ((hc i).trans (by norm_num)))
  have hlead : ((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t))*P =
      P*spectralRemoteLeadingOperator (c n t) t := by
    rw [spectralRemoteLeadingOperator_eq]
    apply ContinuousLinearMap.ext
    intro z
    simp only [mul_apply_eq_comp,smul_apply,map_smul]
    exact congrArg (fun A : SpectralRemoteOperator => (Real.exp t : ℂ)^2 • A z) hd
  have hrem : P*spectralRemoteInitialRemainder c B n t =
      B n t*P-deriv (fun s => spectralRemoteInitialFrame (c n s)) t := by
    exact Ring.mul_inverse_cancel_left _ _ hu
  apply hP.hasDerivAt.congr_deriv
  change _ = (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t))+B n t)*P-
    P*(spectralRemoteLeadingOperator (c n t) t+spectralRemoteInitialRemainder c B n t)
  rw [add_mul,mul_add,hlead,hrem]
  abel

theorem spectralRemote_initial_solution
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator)
    (Y : ℝ → SpectralRemoteSpace) (n : ℕ) (t : ℝ)
    (hc : ∀ i, |c n t i| ≤ 1/32)
    (hP : DifferentiableAt ℝ (fun s => spectralRemoteInitialFrame (c n s)) t)
    (hY : HasDerivAt Y
      (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t)+B n t) (Y t)) t) :
    HasDerivAt (fun s => Ring.inverse (spectralRemoteInitialFrame (c n s)) (Y s))
      ((spectralRemoteLeadingOperator (c n t) t+spectralRemoteInitialRemainder c B n t)
        (Ring.inverse (spectralRemoteInitialFrame (c n t)) (Y t))) t :=
  spectralRemote_intertwining_solution _ _ _ _ t (spectralRemoteInitialFrame_unit (c n t) hc)
    (spectralRemote_initial_frame_equation c B n t hc hP) hY

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite reduction applied to solutions of the physical four-coordinate system. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_physical_reduced_equation
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} (hL : Tendsto L atTop atTop)
    (B : ℕ → ℝ → SpectralRemoteOperator) (Y : ℕ → ℝ → SpectralRemoteSpace)
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (hB : HasUniformLogJetBound L 0 B) (m : ℕ) :
    let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
    let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
    let B' := spectralRemoteInitialRemainder c B
    let d := spectralRemoteReductionData Lambda B' spectralRemoteBlockOperator K m
    let Z := spectralRemotePhysicalReducedSolution c B Y m
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      HasDerivAt (Y n) (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t)+B n t) (Y n t)) t →
      HasDerivAt (Z n) ((Lambda n t+d.1 n t+d.2 n t) (Z n t)) t := by
  dsimp only
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  let B' := spectralRemoteInitialRemainder c B
  let T := spectralRemoteReductionFrame Lambda B' spectralRemoteBlockOperator K m
  have hB' := spectralRemote_initial_remainder_symbol hc hsmall hB
  have hred := (spectralRemote_root_reduction hL hc hsmall B' hB' m).2.2.2.2
  have hP := (spectralRemote_initial_frame_symbols hc hsmall).1.smooth
  filter_upwards [hred,hP,hsmall] with n hn hPn hcn
  intro t ht hY
  have hdP : DifferentiableAt ℝ (fun s => spectralRemoteInitialFrame (c n s)) t :=
    ((hPn t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hfirst := spectralRemote_initial_solution c B (Y n) n t (hcn t ht) hdP hY
  exact spectralRemote_intertwining_solution (T n)
    (fun s => Ring.inverse (spectralRemoteInitialFrame (c n s)) (Y n s))
    (Lambda n t+B' n t) _ t (hn t ht).2.1 (hn t ht).2.2.2.2 hfirst

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReconstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reconstruct the physical state from the reduced coordinates before
applying the endpoint Robin estimate. -/

namespace DefocusingNLS

theorem spectralRemote_reconstruct (P T : SpectralRemoteOperator) (Y : SpectralRemoteSpace)
    (hP : IsUnit P) (hT : IsUnit T) :
    P (T (Ring.inverse T (Ring.inverse P Y))) = Y := by
  change P ((T*Ring.inverse T) (Ring.inverse P Y)) = Y
  rw [Ring.mul_inverse_cancel _ hT]
  change (P*Ring.inverse P) Y = Y
  rw [Ring.mul_inverse_cancel _ hP]
  rfl

theorem spectralRemote_exp_inv_sq (K t : ℝ) : K/(Real.exp t)^2 = K*Real.exp (-2*t) := by
  rw [div_eq_mul_inv,← Real.exp_nat_mul,← Real.exp_neg]
  congr 1
  norm_num

theorem spectralRemote_physical_robin
    (b eta omega E K : ℝ) (T : SpectralRemoteOperator) (Y : SpectralRemoteSpace)
    (hE : 8 ≤ E) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (hcp : |omega/E^2+eta/E^4| ≤ 1/32) (hcm : |-omega/E^2+eta/E^4| ≤ 1/32)
    (hunit : IsUnit T) (hsmall : K/E^2 ≤ 1/6) (hT : ‖T-1‖ ≤ K/E^2)
    (hin : ‖spectralPhysicalDerivativeMap
      (Ring.inverse T (Ring.inverse (spectralRemoteInitialFrame
        (spectralRemoteEndpointCoefficient omega eta E)) Y))‖ ≤
      K/E^2*‖Ring.inverse T (Ring.inverse (spectralRemoteInitialFrame
        (spectralRemoteEndpointCoefficient omega eta E)) Y)‖) :
    let q := spectralRemoteLiouvilleState E Y
    ‖spectralPhysicalDerivativeMap q-
      homogeneousDiagonal
        (Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 b eta omega E) : ℂ))
        (-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta omega E) : ℂ))
          (spectralPhysicalValueMap q)‖ ≤ ((8*K+22)/E)*‖spectralPhysicalValueMap q‖ := by
  let c := spectralRemoteEndpointCoefficient omega eta E
  have hc : ∀ i, |c i| ≤ 1/32 := by
    intro i
    fin_cases i
    · exact hcp
    · exact hcm
  have hP := spectralRemoteInitialFrame_unit c hc
  have hrec := spectralRemote_reconstruct (spectralRemoteInitialFrame c) T Y hP hunit
  have hh := spectralRemote_endpoint_robin b eta omega E K T
    (Ring.inverse T (Ring.inverse (spectralRemoteInitialFrame c) Y))
    hE hb hb1 hK hcp hcm hsmall hT hin
  dsimp only [c] at hrec hh
  simpa only [hrec] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteActualCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Individual symbols and endpoint formulas for the actual angular,
spectral and odd-power coefficients. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_leading_endpoint (omega eta : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    spectralRemoteLeadingCoefficient omega eta n t =
      spectralRemoteEndpointCoefficient (omega n) (eta n) (Real.exp t) := by
  have h4 : eta n/(Real.exp t)^4 = eta n*Real.exp (-4*t) := by
    rw [div_eq_mul_inv,← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    norm_num
  funext i
  fin_cases i <;>
    (first | (simp [spectralRemoteLeadingCoefficient,spectralRemoteEndpointCoefficient, spectralRemote_exp_inv_sq,h4]; all_goals first | (norm_num [spectralRemoteLeadingCoefficient,spectralRemoteEndpointCoefficient, spectralRemote_exp_inv_sq,h4]; done) | rfl | decide) | (norm_num [spectralRemoteLeadingCoefficient,spectralRemoteEndpointCoefficient, spectralRemote_exp_inv_sq,h4]; done) | norm_num [spectralRemoteLeadingCoefficient,spectralRemoteEndpointCoefficient, spectralRemote_exp_inv_sq,h4])

theorem spectralRemote_leading_individual (omega eta : ℕ → ℝ) (n : ℕ) :
    HasLogJetBound 0 (spectralRemoteLeadingCoefficient omega eta n) := by
  let v : Fin 2 → ℝ := fun i => (if i = 0 then 1 else -1)*omega n
  let w : Fin 2 → ℝ := fun _ => eta n
  have hv := (HasLogJetBound.exponential (-2) v).mono (by norm_num : (-2 : ℝ) ≤ 0)
  have hw := (HasLogJetBound.exponential (-4) w).mono (by norm_num : (-4 : ℝ) ≤ 0)
  convert hv.add hw using 1
  all_goals try with_reducible_and_instances rfl
  funext t i
  simp only [spectralRemoteLeadingCoefficient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,w]
  ring

theorem spectralRemote_physical_bounded_individual
    (a b sigma : ℝ) (D C : ℝ → ℂ) (hD : HasLogJetBound 0 D) (hC : HasLogJetBound 0 C) :
    HasLogJetBound 0 (fun t => spectralRemotePhysicalBounded a b sigma (D t) (C t)) := by
  have hL : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let M := |a|+|b|+|sigma|
  have hM : 0 ≤ M := by positivity
  have ha : ∀ᶠ j : ℕ in atTop, |(fun _ : ℕ => a) j| ≤ M :=
    Eventually.of_forall (fun _ => by dsimp only [M] <;> linarith [abs_nonneg b,abs_nonneg sigma])
  have hb : ∀ᶠ j : ℕ in atTop, |(fun _ : ℕ => b) j| ≤ M :=
    Eventually.of_forall (fun _ => by dsimp only [M] <;> linarith [abs_nonneg a,abs_nonneg sigma])
  have hs : ∀ᶠ j : ℕ in atTop, |(fun _ : ℕ => sigma) j| ≤ M :=
    Eventually.of_forall (fun _ => by dsimp only [M] <;> linarith [abs_nonneg a,abs_nonneg b])
  exact (spectralRemote_physical_bounded_symbol hM ha hb hs
    (HasUniformLogJetBound.of_single hD hL) (HasUniformLogJetBound.of_single hC hL)).to_single

theorem spectralRemote_oddPower_individual
    (a b sigma tau : ℝ) (m : ℕ) (hm : 1 ≤ m) (htau : 2*(m : ℝ)*tau = -2)
    (Q : ℝ → ℂ) (hQ : HasLogJetBound tau Q) :
    HasLogJetBound 0 (fun t => spectralRemotePhysicalBounded a b sigma
      (spectralDiagonalCoefficient m (Q t)) (spectralCrossCoefficient m (Q t))) := by
  have hD : HasLogJetBound (-2) (fun t => spectralDiagonalCoefficient m (Q t)) := by
    simpa only [htau] using hQ.spectralDiagonal m
  have hC : HasLogJetBound (-2) (fun t => spectralCrossCoefficient m (Q t)) := by
    simpa only [htau] using hQ.spectralCross m hm
  exact spectralRemote_physical_bounded_individual a b sigma _ _
    (hD.mono (by norm_num)) (hC.mono (by norm_num))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The qualitative incoming decay used to remove the endpoint at infinity.
Solving the incoming equation for its large, invertible leading term gains
two powers at every step, including every fixed logarithmic derivative. -/

open Set Filter Topology
namespace DefocusingNLS

theorem HasLogJetBound.eventually_congr {σ : ℝ} {f g : ℝ → ℂ}
    (hf : HasLogJetBound σ f) (hfg : f =ᶠ[atTop] g) : HasLogJetBound σ g := by
  obtain ⟨L,hL⟩ := hf.smooth
  obtain ⟨S,hS⟩ := eventually_atTop.mp hfg
  have heq : EqOn f g (Ioi S) := fun t ht => hS t ht.le
  refine ⟨⟨max L S,?_⟩,?_⟩
  · exact (hL.mono (Ioi_subset_Ioi (le_max_left _ _))).congr
      (fun t ht => (hS t ((le_max_right L S).trans ht.le)).symm)
  · intro k
    obtain ⟨C,hC,hbound⟩ := hf.bound k
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound,eventually_gt_atTop S] with t ht htS
    rw [← heq.iteratedDeriv_of_isOpen isOpen_Ioi k htS]
    exact ht

theorem spectralRemote_incoming_gain (sigma tau : ℝ) (htau : tau ≤ sigma)
    (a b f y : ℝ → ℂ)
    (ha : HasLogJetBound 0 a) (hb : HasLogJetBound 0 b)
    (hf : HasLogJetBound tau f) (hy : HasLogJetBound sigma y)
    (hsolve : ∀ᶠ t in atTop, y t = (Real.exp (-2*t) : ℂ)*a t*(deriv y t-b t*y t-f t)) :
    HasLogJetBound (sigma-2) y := by
  have hby : HasLogJetBound sigma (fun t => b t*y t) := by
    simpa only [zero_add] using hb.mul hy
  have hterm := (hy.deriv.sub hby).sub (hf.mono htau)
  have hat : HasLogJetBound sigma (fun t => a t*(deriv y t-b t*y t-f t)) := by
    simpa only [zero_add] using ha.mul hterm
  have hexp : HasLogJetBound (-2) (fun t : ℝ => (Real.exp (-2*t) : ℂ)) := by
    simpa only [Complex.real_smul,mul_one] using HasLogJetBound.exponential (-2) (1 : ℂ)
  have hres : HasLogJetBound (sigma-2)
      (fun t => (Real.exp (-2*t) : ℂ)*a t*(deriv y t-b t*y t-f t)) := by
    have he : (-2 : ℝ)+sigma = sigma-2 := by ring
    simpa only [he,mul_assoc] using hexp.mul hat
  exact hres.eventually_congr (hsolve.mono (fun _ ht => ht.symm))

theorem spectralRemote_incoming_iterate (sigma tau : ℝ) (N : ℕ)
    (a b f y : ℝ → ℂ)
    (ha : HasLogJetBound 0 a) (hb : HasLogJetBound 0 b)
    (hf : HasLogJetBound tau f) (hy : HasLogJetBound sigma y)
    (hsolve : ∀ᶠ t in atTop, y t = (Real.exp (-2*t) : ℂ)*a t*(deriv y t-b t*y t-f t))
    (htau : tau ≤ sigma-2*(N : ℝ)) :
    HasLogJetBound (sigma-2*(N : ℝ)) y := by
  induction N with
  | zero => simpa only [Nat.cast_zero,mul_zero,sub_zero] using hy
  | succ N ih =>
    have htau' : tau ≤ sigma-2*(N : ℝ) := by
      push_cast at htau
      linarith
    have hs := spectralRemote_incoming_gain (sigma-2*(N : ℝ)) tau htau' a b f y
      ha hb hf (ih htau') hsolve
    have he : sigma-2*((N+1 : ℕ) : ℝ) = (sigma-2*(N : ℝ))-2 := by push_cast <;> ring
    rwa [he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatchedCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matched profile supplies the individual nonlinear coefficient
symbols required for the qualitative part of remote reduction. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralRemote_matched_profile_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) :
    HasLogJetBound (radialShootingNu (n+radialInnerShootingThreshold) z).re
      (fun t => radialMatchedProfile n z (Real.exp t)) := by
  have hh := homogeneousPhysicalProfile_logJetBound
    (radialShootingNu (n+radialInnerShootingThreshold) z) _
    (radialExteriorCanonical_logJetBound _ _ _ _ hX (radialShootingM_ne_zero z))
  apply hh.eventually_congr
  filter_upwards [eventually_gt_atTop (Real.log innerBoundaryRadius)] with t ht
  have hr : innerBoundaryRadius < Real.exp t := by
    have hpos : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    simpa only [Real.exp_log hpos] using Real.exp_lt_exp.mpr ht
  simp only [radialMatchedProfile,ite_eq_right hr.not_ge,
    radialShootingExteriorProfile,radialPhysicalExterior,Real.log_exp]

theorem spectralRemote_matched_bounded_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (sigma : ℝ) :
    HasLogJetBound 0 (fun t => spectralRemotePhysicalBounded (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) sigma
      (spectralDiagonalCoefficient (n+radialInnerShootingThreshold) (radialMatchedProfile n z (Real.exp t)))
      (spectralCrossCoefficient (n+radialInnerShootingThreshold) (radialMatchedProfile n z (Real.exp t)))) := by
  let m := n+radialInnerShootingThreshold
  have hm : 1 ≤ m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hnu : (radialShootingNu m z).re = -2*radialShootingA n := by
    rw [radialShootingNu_physical n z]
    simp [Complex.mul_re,Complex.mul_im]
  have hscale : 2*(m : ℝ)*(radialShootingNu m z).re = -2 := by
    rw [hnu]
    have ha := radialShootingA_power n (profileMatchingParameter z)
    change 2*radialShootingA n*(m : ℝ) = 1 at ha
    nlinarith
  exact spectralRemote_oddPower_individual _ _ sigma _ m hm hscale _
    (spectralRemote_matched_profile_symbol n z hX)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFamilyComposition
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Composition with a varying smooth family whose fixed spatial jets are
uniformly bounded along the given curves. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_family_composition
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (f : ℕ → ℝ → A) (g : ℕ → A → B)
    (hf : HasUniformLogJetBound L 0 f) (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hjet : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      ‖iteratedFDeriv ℝ k (g n) (f n t)‖ ≤ M) :
    HasUniformLogJetBound L 0 (fun n t => g n (f n t)) := by
  refine ⟨hf.smooth.mono (fun n hn => (hg n).comp_contDiffOn hn),?_⟩
  intro k
  choose U hU hu using hf.bound
  choose V hV hv using hjet
  let D := max (∑ i ∈ Finset.range (k+1), U i) 1
  let K := ∑ i ∈ Finset.range (k+1), V i
  have hD : 1 ≤ D := le_max_right _ _
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hV i)
  refine ⟨(k.factorial : ℝ)*K*D^k,by positivity,?_⟩
  have hi : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedDeriv i (f n) t‖ ≤ U i := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using
      (eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hu i)
  have ho : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedFDeriv ℝ i (g n) (f n t)‖ ≤ V i :=
    (eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hv i)
  filter_upwards [hi,ho,hf.smooth,hL.eventually (eventually_ge_atTop (0 : ℝ))]
    with n hin hon hfn hLn
  intro t ht
  have houter : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (g n) (f n t)‖ ≤ K := by
    intro i hik
    have him : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    exact (hon i him t ht).trans (Finset.single_le_sum (fun j _ => hV j) him)
  have hinner : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedDeriv i (f n) t‖ ≤ D*Real.exp (0*t) := by
    intro i hi hik
    simp only [zero_mul,Real.exp_zero,mul_one]
    have him : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    exact (hin i him t ht).trans ((Finset.single_le_sum (fun j _ => hU j) him).trans
      (le_max_left _ _))
  have hh := spectralRemote_composition_growth (f n) (g n) (L n) t 0 D K k hfn (hg n)
    ht (hLn.trans ht.le) le_rfl hD houter hinner
  simpa only [mul_zero,zero_mul,Real.exp_zero,mul_one] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteNonlinearSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for both circular components of the odd-power derivative
on a strictly subunit profile family. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_circular_parts (m : ℕ) (z : ℂ) :
    spectralRemoteDiagonalPart (fderiv ℝ (oddPowerNonlinearity m) z) =
      spectralDiagonalCoefficient m z ∧
    spectralRemoteCrossPart (fderiv ℝ (oddPowerNonlinearity m) z) =
      spectralCrossCoefficient m z := by
  rw [(hasFDerivAt_oddPowerNonlinearity m z).fderiv]
  constructor
  · change (1/2 : ℂ)*(oddPowerDerivative m z 1-Complex.I*oddPowerDerivative m z Complex.I) = _
    rw [spectralCoefficient_decomposition,spectralCoefficient_decomposition]
    simp only [star_one,mul_one,Complex.star_def,Complex.conj_I]
    linear_combination -(spectralDiagonalCoefficient m z-spectralCrossCoefficient m z)/2 * Complex.I_sq
  · change (1/2 : ℂ)*(oddPowerDerivative m z 1+Complex.I*oddPowerDerivative m z Complex.I) = _
    rw [spectralCoefficient_decomposition,spectralCoefficient_decomposition]
    simp only [star_one,mul_one,Complex.star_def,Complex.conj_I]
    linear_combination (spectralDiagonalCoefficient m z-spectralCrossCoefficient m z)/2 * Complex.I_sq

theorem spectralRemote_nonlinear_derivative_symbol
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (q : ℕ → ℝ → ℂ)
    (hq : HasUniformLogJetBound L 0 q) (rho : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hb : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖q n t‖ ≤ rho) :
    HasUniformLogJetBound L 0 (fun n t => fderiv ℝ (oddPowerNonlinearity (m n)) (q n t)) := by
  apply spectralRemote_family_composition hL q
    (fun n => fderiv ℝ (oddPowerNonlinearity (m n))) hq
  · intro n
    exact (contDiff_oddPowerNonlinearity (m n)).fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · intro k
    refine ⟨1,zero_le_one,?_⟩
    have hh := hm.eventually (homogeneous_oddPower_derivatives_subunit (k+1) rho hrho hrho1 1 (by norm_num))
    filter_upwards [hh,hb] with n hn hbn
    intro t ht
    rw [norm_iteratedFDeriv_fderiv]
    exact (hn _ (hbn t ht)).le

theorem spectralRemote_nonlinear_circular_symbols
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (q : ℕ → ℝ → ℂ)
    (hq : HasUniformLogJetBound L 0 q) (rho : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hb : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖q n t‖ ≤ rho) :
    HasUniformLogJetBound L 0 (fun n t => spectralDiagonalCoefficient (m n) (q n t)) ∧
    HasUniformLogJetBound L 0 (fun n t => spectralCrossCoefficient (m n) (q n t)) := by
  have hd := spectralRemote_nonlinear_derivative_symbol hL m hm q hq rho hrho hrho1 hb
  constructor
  · simpa only [(spectralRemote_circular_parts _ _).1] using hd.map spectralRemoteDiagonalPart
  · simpa only [(spectralRemote_circular_parts _ _).2] using hd.map spectralRemoteCrossPart

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalCoefficientScale
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical odd-power coefficients have a fixed decaying radial factor;
the only residual phase frequency is twice the profile exponent's imaginary part. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

private theorem exponential_powers (nu : ℂ) (t : ℝ) (r s : ℕ) :
    Complex.exp (nu*(t : ℂ))^r * star (Complex.exp (nu*(t : ℂ)))^s =
      Complex.exp (((r : ℂ)*nu+(s : ℂ)*star nu)*(t : ℂ)) := by
  simp only [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    ← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  ring

theorem spectralRemote_physical_coefficient_factors (m : ℕ) (hm : 1 ≤ m)
    (nu q : ℂ) (t : ℝ) (hscale : 2*(m : ℝ)*nu.re = -2) :
    spectralDiagonalCoefficient m (Complex.exp (nu*(t : ℂ))*q) =
      Complex.exp ((-2 : ℂ)*(t : ℂ))*spectralDiagonalCoefficient m q ∧
    spectralCrossCoefficient m (Complex.exp (nu*(t : ℂ))*q) =
      Complex.exp (((-2 : ℂ)+2*Complex.I*(nu.im : ℂ))*(t : ℂ))*spectralCrossCoefficient m q := by
  have hd : (m : ℂ)*nu+(m : ℂ)*star nu = -2 := by
    apply Complex.ext
    · norm_num [Complex.mul_re]
      nlinarith [hscale]
    · simp [Complex.mul_im]
  have hc : ((m+1 : ℕ) : ℂ)*nu+((m-1 : ℕ) : ℂ)*star nu =
      (-2 : ℂ)+2*Complex.I*(nu.im : ℂ) := by
    rw [Nat.cast_add,Nat.cast_sub hm]
    push_cast
    apply Complex.ext
    · norm_num [Complex.mul_re,Complex.mul_im]
      nlinarith [hscale]
    · norm_num [Complex.mul_re,Complex.mul_im]
      ring
  constructor
  · calc
      _ = (Complex.exp (nu*(t : ℂ))^m*star (Complex.exp (nu*(t : ℂ)))^m)*
          spectralDiagonalCoefficient m q := by
        simp only [spectralDiagonalCoefficient,star_mul,mul_pow]
        ring
      _ = _ := by rw [exponential_powers,hd]
  · calc
      _ = (Complex.exp (nu*(t : ℂ))^(m+1)*star (Complex.exp (nu*(t : ℂ)))^(m-1))*
          spectralCrossCoefficient m q := by
        simp only [spectralCrossCoefficient,star_mul,mul_pow]
        ring
      _ = _ := by rw [exponential_powers,hc]

theorem spectralRemote_complex_exponential_symbol
    {L : ℕ → ℝ} (nu : ℕ → ℂ) (B sigma : ℝ) (hB : 0 ≤ B)
    (hb : ∀ᶠ n in atTop, ‖nu n‖ ≤ B) (hre : ∀ n, (nu n).re = sigma) :
    HasUniformLogJetBound L sigma (fun n t => Complex.exp (nu n*(t : ℂ))) := by
  refine ⟨Eventually.of_forall (fun n => (radial_complexExp_contDiff (nu n)).contDiffOn),?_⟩
  intro k
  refine ⟨B^k,pow_nonneg hB _,?_⟩
  filter_upwards [hb] with n hn
  intro t ht
  rw [radial_complexExp_iteratedDeriv,norm_mul,norm_pow,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hre]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (Real.exp_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform physical odd-power coefficient symbols. The radial decay order
is independent of the growing nonlinearity power. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_physical_nonlinear_symbols
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (nu : ℕ → ℂ)
    (hscale : ∀ n, 2*(m n : ℝ)*(nu n).re = -2)
    (B : ℝ) (hB : 0 ≤ B) (hnu : ∀ᶠ n in atTop, |(nu n).im| ≤ B)
    (q : ℕ → ℝ → ℂ) (hq : HasUniformLogJetBound L 0 q)
    (rho : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hb : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖q n t‖ ≤ rho) :
    HasUniformLogJetBound L (-2) (fun n t =>
      spectralDiagonalCoefficient (m n) (Complex.exp (nu n*(t : ℂ))*q n t)) ∧
    HasUniformLogJetBound L (-2) (fun n t =>
      spectralCrossCoefficient (m n) (Complex.exp (nu n*(t : ℂ))*q n t)) := by
  obtain ⟨hd,hc⟩ := spectralRemote_nonlinear_circular_symbols hL m hm q hq rho hrho hrho1 hb
  have he : HasUniformLogJetBound L (-2) (fun (_ : ℕ) t => Complex.exp ((-2 : ℂ)*(t : ℂ))) :=
    spectralRemote_complex_exponential_symbol (fun _ => -2) 2 (-2) (by norm_num)
      (Eventually.of_forall (fun _ => by norm_num)) (fun _ => by norm_num)
  let beta := fun n => (-2 : ℂ)+2*Complex.I*((nu n).im : ℂ)
  have hbeta : ∀ᶠ n in atTop, ‖beta n‖ ≤ 2+2*B := by
    filter_upwards [hnu] with n hn
    calc
      _ ≤ ‖(-2 : ℂ)‖+‖2*Complex.I*((nu n).im : ℂ)‖ := norm_add_le _ _
      _ = 2+2*|(nu n).im| := by norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by linarith
  have heb := spectralRemote_complex_exponential_symbol (L := L) beta (2+2*B) (-2)
    (by positivity) hbeta (fun n => by simp [beta,Complex.mul_re,Complex.mul_im])
  have hmp : ∀ᶠ n in atTop, 1 ≤ m n := hm.eventually (eventually_ge_atTop 1)
  constructor
  · have hprod : HasUniformLogJetBound L (-2) (fun n t =>
        Complex.exp ((-2 : ℂ)*(t : ℂ))*spectralDiagonalCoefficient (m n) (q n t)) := by
      simpa only [add_zero] using he.mul hd
    apply hprod.eventually_congr
    filter_upwards [hmp] with n hn
    intro t ht
    exact (spectralRemote_physical_coefficient_factors (m n) hn (nu n) (q n t) t (hscale n)).1.symm
  · have hprod : HasUniformLogJetBound L (-2) (fun n t =>
        Complex.exp (beta n*(t : ℂ))*spectralCrossCoefficient (m n) (q n t)) := by
      simpa only [add_zero] using heb.mul hc
    apply hprod.eventually_congr
    filter_upwards [hmp] with n hn
    intro t ht
    exact (spectralRemote_physical_coefficient_factors (m n) hn (nu n) (q n t) t (hscale n)).2.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatchedUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles supply the uniform physical coefficient
symbols used by the remote outgoing Robin estimate. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralRemote_matched_uniform_coefficients
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    HasUniformLogJetBound L (-2) (fun i t =>
      spectralDiagonalCoefficient (s i+radialInnerShootingThreshold)
        (radialMatchedProfile (s i) (z i) (Real.exp t))) ∧
    HasUniformLogJetBound L (-2) (fun i t =>
      spectralCrossCoefficient (s i+radialInnerShootingThreshold)
        (radialMatchedProfile (s i) (z i) (Real.exp t))) := by
  let m := fun i => s i+radialInnerShootingThreshold
  have hms : StrictMono m := fun i j hij => Nat.add_lt_add_right (hs hij) _
  let nu := fun i => radialShootingNu (m i) (z i)
  let q := fun i t => (radialExteriorCanonical (nu i) (m i) (radialShootingM (z i))
    (Real.log innerBoundaryRadius) t).1
  have hnu : Tendsto nu atTop (𝓝 (-2*radialShootingQ z0)) :=
    radialShootingNu_subsequence_tendsto m hms z z0 hz
  have ha := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨delta,rho,hd,hdm,hasmall,hrho,hupper,hlower⟩ := radialShooting_free_annulus z0
  obtain ⟨hq,r,hr,hr1,hqb⟩ := spectralRemote_exterior_subsequence_symbol m hms nu
    (fun i => radialShootingM (z i)) (radialShootingQ z0) (radialShootingM z0)
    (by simp [radialShootingQ]) hnu ha delta rho (Real.log innerBoundaryRadius)
    hd hdm hasmall hrho hupper hlower L hL
  have hscale : ∀ i, 2*(m i : ℝ)*(nu i).re = -2 := by
    intro i
    have he : (nu i).re = -2*radialShootingA (s i) := by
      dsimp only [nu,m]
      rw [radialShootingNu_physical]
      simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    have hh := radialShootingA_power (s i) (profileMatchingParameter (z i))
    change 2*radialShootingA (s i)*(m i : ℝ) = 1 at hh
    nlinarith
  let B := ‖-2*radialShootingQ z0‖+1
  have hB : 0 ≤ B := by positivity
  have hnuB : ∀ᶠ i in atTop, |(nu i).im| ≤ B := by
    filter_upwards [hnu.norm.eventually (gt_mem_nhds
      (show ‖-2*radialShootingQ z0‖ < B from by dsimp only [B] <;> linarith))] with i hi
    exact (Complex.abs_im_le_norm _).trans hi.le
  obtain ⟨hD,hC⟩ := spectralRemote_physical_nonlinear_symbols hL m hms.tendsto_atTop nu
    hscale B hB hnuB q hq r hr hr1 hqb
  have heq : ∀ᶠ i in atTop, ∀ t ∈ Ioi (L i),
      Complex.exp (nu i*(t : ℂ))*q i t = radialMatchedProfile (s i) (z i) (Real.exp t) := by
    filter_upwards [hL.eventually (eventually_ge_atTop (Real.log innerBoundaryRadius))] with i hi
    intro t ht
    have hr0 : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    have hrt : innerBoundaryRadius < Real.exp t := by
      simpa only [Real.exp_log hr0] using Real.exp_lt_exp.mpr (hi.trans_lt ht)
    simp only [radialMatchedProfile,ite_eq_right hrt.not_ge,radialShootingExteriorProfile,
      radialPhysicalExterior,Real.log_exp,nu,m,q]
  exact ⟨hD.eventually_congr (heq.mono (fun i hi t ht => congrArg _ (hi t ht))),
    hC.eventually_congr (heq.mono (fun i hi t ht => congrArg _ (hi t ht)))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatchedBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform bounded Euler remainder for actual matched profiles in the
spectral counting strip. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralRemote_matched_uniform_bounded
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (sigma : ℕ → ℝ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ sigma i) (hupper : ∀ i, sigma i ≤ 4) :
    HasUniformLogJetBound L 0 (fun i t => spectralRemotePhysicalBounded
      (radialShootingA (s i)) (radialShootingB (profileMatchingParameter (z i))) (sigma i)
      (spectralDiagonalCoefficient (s i+radialInnerShootingThreshold)
        (radialMatchedProfile (s i) (z i) (Real.exp t)))
      (spectralCrossCoefficient (s i+radialInnerShootingThreshold)
        (radialMatchedProfile (s i) (z i) (Real.exp t)))) := by
  obtain ⟨hD,hC⟩ := spectralRemote_matched_uniform_coefficients s hs z z0 hz L hL
  apply spectralRemote_physical_bounded_symbol (M := 4) (by norm_num)
    (D := fun i t => spectralDiagonalCoefficient (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i) (Real.exp t)))
    (C := fun i t => spectralCrossCoefficient (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i) (Real.exp t)))
  · exact Eventually.of_forall (fun i => by
      have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
      rw [abs_of_pos ha.1]
      linarith [ha.2])
  · exact Eventually.of_forall (fun i => by
      have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
      rw [abs_of_pos (by linarith [hb.1])]
      linarith [hb.2])
  · exact Eventually.of_forall (fun i => abs_le.mpr ⟨by linarith [hhalf i],hupper i⟩)
  · exact hD.mono hL (by norm_num)
  · exact hC.mono hL (by norm_num)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIndividualOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bilinear operations on the individual outgoing-tail symbols. -/

open Filter Topology
namespace DefocusingNLS
namespace HasLogJetBound

theorem bilinear {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {sigma tau : ℝ} {f : ℝ → A} {g : ℝ → B}
    (hf : HasLogJetBound sigma f) (hg : HasLogJetBound tau g)
    (T : A →L[ℝ] B →L[ℝ] C) :
    HasLogJetBound (sigma+tau) (fun t => T (f t) (g t)) := by
  have hL : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((HasUniformLogJetBound.of_single hf hL).bilinear
    (HasUniformLogJetBound.of_single hg hL) T).to_single

theorem apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {sigma tau : ℝ} {f : ℝ → A →L[ℝ] B} {g : ℝ → A}
    (hf : HasLogJetBound sigma f) (hg : HasLogJetBound tau g) :
    HasLogJetBound (sigma+tau) (fun t => f t (g t)) :=
  hf.bilinear hg (ContinuousLinearMap.id ℝ (A →L[ℝ] B))

end HasLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Restricting the finite reduction to one parameter preserves its exact
formula. Individual tail bounds can therefore be used without exchanging
the parameter and derivative quantifiers of the uniform estimates. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemoteReductionData_restrict
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator) (P : SpectralRemoteSuperOperator)
    (K : ℕ → ℝ → SpectralRemoteSuperOperator) (m n : ℕ) :
    spectralRemoteReductionData (fun _ => Lambda n) (fun _ => B n) P (fun _ => K n) m =
      (fun _ => (spectralRemoteReductionData Lambda B P K m).1 n,
       fun _ => (spectralRemoteReductionData Lambda B P K m).2 n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [spectralRemoteReductionData,ih]

theorem spectralRemoteReductionFrame_restrict
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator) (P : SpectralRemoteSuperOperator)
    (K : ℕ → ℝ → SpectralRemoteSuperOperator) (m n : ℕ) :
    spectralRemoteReductionFrame (fun _ => Lambda n) (fun _ => B n) P (fun _ => K n) m =
      fun _ => spectralRemoteReductionFrame Lambda B P K m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [spectralRemoteReductionFrame,spectralRemoteReductionChange,
        spectralRemoteReductionData_restrict,ih]

theorem spectralRemote_root_reduction_single
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator) (m n : ℕ)
    (hc : HasLogJetBound 0 (c n)) (hB : HasLogJetBound 0 (B n))
    (hsmall : ∀ᶠ t in atTop, ∀ k, |c n t k| ≤ 1/32) :
    let Lambda := fun j t => spectralRemoteLeadingOperator (c j t) t
    let K := fun j t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c j t))
    let d := spectralRemoteReductionData Lambda B spectralRemoteBlockOperator K m
    let T := spectralRemoteReductionFrame Lambda B spectralRemoteBlockOperator K m
    HasLogJetBound 0 (d.1 n) ∧ HasLogJetBound (-2*(m : ℝ)) (d.2 n) ∧
      HasLogJetBound (-2) (fun t => T n t-1) ∧
      HasLogJetBound 0 (fun t => Ring.inverse (T n t)) := by
  let Lambda := fun j t => spectralRemoteLeadingOperator (c j t) t
  let K := fun j t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c j t))
  have hL : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨S,hS⟩ := eventually_atTop.mp hsmall
  have hs : ∀ᶠ j : ℕ in atTop, ∀ t ∈ Ioi (j : ℝ), ∀ k, |c n t k| ≤ 1/32 := by
    filter_upwards [hL.eventually (eventually_ge_atTop S)] with j hj
    intro t ht
    exact hS t (hj.trans ht.le)
  have hd := spectralRemote_root_reduction hL (HasUniformLogJetBound.of_single hc hL)
    hs (fun _ => B n) (HasUniformLogJetBound.of_single hB hL) m
  change HasUniformLogJetBound _ _
      (spectralRemoteReductionData (fun _ => Lambda n) (fun _ => B n)
        spectralRemoteBlockOperator (fun _ => K n) m).1 ∧ _ at hd
  rw [spectralRemoteReductionData_restrict Lambda B spectralRemoteBlockOperator K m n,
    spectralRemoteReductionFrame_restrict Lambda B spectralRemoteBlockOperator K m n] at hd
  exact ⟨hd.1.to_single,hd.2.1.to_single,hd.2.2.1.to_single,hd.2.2.2.1.to_single⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalIndividual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Individual outgoing symbols pass through both actual changes of frame.
These estimates are used only for qualitative cancellation at infinity. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_initial_individual
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator) (n : ℕ)
    (hc : HasLogJetBound 0 (c n)) (hB : HasLogJetBound 0 (B n))
    (hsmall : ∀ᶠ t in atTop, ∀ k, |c n t k| ≤ 1/32) :
    HasLogJetBound 0 (fun t => spectralRemoteInitialFrame (c n t)) ∧
      HasLogJetBound 0 (fun t => Ring.inverse (spectralRemoteInitialFrame (c n t))) ∧
      HasLogJetBound 0 (spectralRemoteInitialRemainder c B n) := by
  have hL : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨S,hS⟩ := eventually_atTop.mp hsmall
  have hs : ∀ᶠ j : ℕ in atTop, ∀ t ∈ Ioi (j : ℝ), ∀ k, |c n t k| ≤ 1/32 := by
    filter_upwards [hL.eventually (eventually_ge_atTop S)] with j hj
    intro t ht
    exact hS t (hj.trans ht.le)
  have hf := spectralRemote_initial_frame_symbols (HasUniformLogJetBound.of_single hc hL) hs
  have hp := hf.1.to_single
  have hi := hf.2.to_single
  refine ⟨hp,hi,?_⟩
  have hprod : HasLogJetBound 0 (fun t => B n t*spectralRemoteInitialFrame (c n t)) := by
    simpa only [zero_add] using hB.mul hp
  have hh := hi.mul (hprod.sub hp.deriv)
  convert hh using 1
  all_goals first | rfl | norm_num | (funext t; rfl)

theorem spectralRemote_physical_reduced_individual
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator)
    (Y : ℕ → ℝ → SpectralRemoteSpace) (m n : ℕ) (sigma : ℝ)
    (hc : HasLogJetBound 0 (c n)) (hB : HasLogJetBound 0 (B n))
    (hY : HasLogJetBound sigma (Y n))
    (hsmall : ∀ᶠ t in atTop, ∀ k, |c n t k| ≤ 1/32) :
    HasLogJetBound sigma (spectralRemotePhysicalReducedSolution c B Y m n) := by
  obtain ⟨_,hi,hB'⟩ := spectralRemote_initial_individual c B n hc hB hsmall
  have hd := spectralRemote_root_reduction_single c (spectralRemoteInitialRemainder c B) m n hc hB' hsmall
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ SpectralRemoteSpace SpectralRemoteSpace ℝ ℝ
  have hh := (hd.2.2.2.map restrict).apply ((hi.map restrict).apply hY)
  convert hh using 1
  · ring
  · rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Each incoming coordinate of the reduced block system is a scalar equation. -/

namespace DefocusingNLS

theorem spectralRemoteCoordinate_apply (i : SpectralRemoteIndex) (z : SpectralRemoteSpace) :
    spectralRemoteCoordinate i z = spectralRemoteBasis.repr z i := rfl

theorem spectralRemoteMatrixOperator_coordinate (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ)
    (z : SpectralRemoteSpace) (i : SpectralRemoteIndex) :
    spectralRemoteCoordinate i (spectralRemoteMatrixOperator M z) =
      ∑ j, M i j*spectralRemoteCoordinate j z := by
  change spectralRemoteBasis.repr (M.toLin spectralRemoteBasis spectralRemoteBasis z) i = _
  rw [Matrix.repr_toLin]
  rfl

theorem spectralRemote_incoming_block (i j : SpectralRemoteIndex) (hi : i.2 = 1) :
    spectralRemoteBlock i = spectralRemoteBlock j ↔ i = j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  dsimp only [Prod.snd] at hi
  subst b
  fin_cases a <;> fin_cases c <;> fin_cases d <;> simp [spectralRemoteBlock]

theorem spectralRemote_incoming_row (A : SpectralRemoteOperator)
    (hA : spectralRemoteBlockOperator A = A) (i : SpectralRemoteIndex) (hi : i.2 = 1)
    (z : SpectralRemoteSpace) :
    spectralRemoteCoordinate i (A z) = spectralRemoteOperatorMatrix A i i*spectralRemoteCoordinate i z := by
  have hm : spectralRemoteBlockPart (spectralRemoteOperatorMatrix A) = spectralRemoteOperatorMatrix A := by
    have hh := congrArg spectralRemoteOperatorMatrix hA
    simpa only [spectralRemoteBlockOperator_apply,spectralRemoteOperatorMatrix_inverse] using hh
  rw [← spectralRemoteMatrixOperator_inverse A,spectralRemoteMatrixOperator_coordinate]
  rw [spectralRemoteOperatorMatrix_inverse]
  apply Finset.sum_eq_single i
  · intro j _ hij
    have hn : spectralRemoteBlock i ≠ spectralRemoteBlock j := by
      intro h
      exact hij ((spectralRemote_incoming_block i j hi).mp h).symm
    have hz := congrFun (congrFun hm i) j
    simp only [spectralRemoteBlockPart,hn,ite_false, if_false] at hz
    rw [← hz,zero_mul]
  · simp

theorem spectralRemote_diagonal_coordinate (d : SpectralRemoteIndex → ℂ)
    (z : SpectralRemoteSpace) (i : SpectralRemoteIndex) :
    spectralRemoteCoordinate i (spectralRemoteMatrixOperator (Matrix.diagonal d) z) =
      d i*spectralRemoteCoordinate i z := by
  change spectralRemoteBasis.repr
    ((Matrix.diagonal d).toLin spectralRemoteBasis spectralRemoteBasis z) i = _
  rw [Matrix.repr_toLin,Matrix.mulVec_diagonal]
  rfl

theorem spectralRemote_incoming_equation
    (Y : ℝ → SpectralRemoteSpace) (c : Fin 2 → ℝ) (A R : SpectralRemoteOperator)
    (i : SpectralRemoteIndex) (hi : i.2 = 1) (hA : spectralRemoteBlockOperator A = A)
    (t : ℝ) (hY : HasDerivAt Y ((spectralRemoteLeadingOperator c t+A+R) (Y t)) t) :
    HasDerivAt (fun s => spectralRemoteCoordinate i (Y s))
      (((Real.exp t : ℂ)^2*spectralRemoteDiagonalRoot c i+spectralRemoteOperatorMatrix A i i)*
        spectralRemoteCoordinate i (Y t)+spectralRemoteCoordinate i (R (Y t))) t := by
  have hd := (spectralRemoteCoordinate i).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t hY
  apply hd.congr_deriv
  simp only [ContinuousLinearMap.coe_restrictScalars',add_apply,map_add,
    spectralRemoteLeadingOperator,spectralRemote_diagonal_coordinate,
    spectralRemote_incoming_row A hA i hi,add_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Four-coordinate energy estimates for the remote evolution; the imaginary leading part cancels. -/

namespace DefocusingNLS

theorem spectralRemoteEnergy_nonneg (z : SpectralRemoteSpace) : 0 ≤ spectralRemoteEnergy z :=
  add_nonneg (homogeneousPairEnergy_nonneg _) (homogeneousPairEnergy_nonneg _)

theorem spectralRemoteEnergy_lower (z : SpectralRemoteSpace) : ‖z‖^2 ≤ spectralRemoteEnergy z := by
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [Prod.norm_def,max_eq_right h]
    exact (homogeneousPairEnergy_lower _).trans (le_add_of_nonneg_left (homogeneousPairEnergy_nonneg _))
  · rw [Prod.norm_def,max_eq_left h]
    exact (homogeneousPairEnergy_lower _).trans (le_add_of_nonneg_right (homogeneousPairEnergy_nonneg _))

theorem spectralRemoteEnergy_upper (z : SpectralRemoteSpace) : spectralRemoteEnergy z ≤ 4*‖z‖^2 := by
  have hp := homogeneousPairEnergy_upper z.1
  have hm := homogeneousPairEnergy_upper z.2
  have hpn := (sq_le_sq₀ (norm_nonneg z.1) (norm_nonneg z)).mpr (norm_fst_le z)
  have hmn := (sq_le_sq₀ (norm_nonneg z.2) (norm_nonneg z)).mpr (norm_snd_le z)
  dsimp only [spectralRemoteEnergy]
  nlinarith

theorem spectralRemoteReal_bound (z e : SpectralRemoteSpace) :
    |spectralRemoteReal z e| ≤ 4*‖z‖*‖e‖ := by
  have hp := homogeneousPairReal_bound z.1 e.1
  have hm := homogeneousPairReal_bound z.2 e.2
  calc
    _ ≤ |homogeneousPairReal z.1 e.1|+|homogeneousPairReal z.2 e.2| := abs_add_le _ _
    _ ≤ 2*‖z.1‖*‖e.1‖+2*‖z.2‖*‖e.2‖ := add_le_add hp hm
    _ ≤ 2*‖z‖*‖e‖+2*‖z‖*‖e‖ := by
      gcongr <;> first | exact norm_fst_le _ | exact norm_snd_le _
    _ = _ := by ring

theorem spectralRemoteReal_skew (z e : SpectralRemoteSpace) (omega : SpectralRemoteIndex → ℝ) :
    spectralRemoteReal z (spectralRemoteSkew omega z+e) = spectralRemoteReal z e := by
  simp only [spectralRemoteReal,spectralRemoteSkew,homogeneousPairReal,Prod.fst_add,Prod.snd_add,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem spectralRemoteEnergy_hasDerivAt (Y : ℝ → SpectralRemoteSpace) (e : SpectralRemoteSpace)
    (t : ℝ) (hY : HasDerivAt Y e t) :
    HasDerivAt (fun s => spectralRemoteEnergy (Y s)) (2*spectralRemoteReal (Y t) e) t := by
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hd := (homogeneousPairEnergy_hasDerivAt hp).add (homogeneousPairEnergy_hasDerivAt hm)
  refine hd.congr_deriv (Eq.symm ?_)
  · change 2*(homogeneousPairReal (Y t).1 e.1+homogeneousPairReal (Y t).2 e.2) =
      2*homogeneousPairReal (Y t).1 e.1+2*homogeneousPairReal (Y t).2 e.2
    ring

theorem spectralRemoteEnergy_skew_bound (Y : ℝ → SpectralRemoteSpace)
    (e : SpectralRemoteSpace) (omega : SpectralRemoteIndex → ℝ) (t C : ℝ) (hC : 0 ≤ C)
    (hY : HasDerivAt Y (spectralRemoteSkew omega (Y t)+e) t)
    (he : ‖e‖ ≤ C*‖Y t‖) :
    HasDerivAt (fun s => spectralRemoteEnergy (Y s)) (2*spectralRemoteReal (Y t) e) t ∧
      |2*spectralRemoteReal (Y t) e| ≤ 8*C*spectralRemoteEnergy (Y t) := by
  refine ⟨?_,?_⟩
  · simpa only [spectralRemoteReal_skew] using spectralRemoteEnergy_hasDerivAt Y _ t hY
  · calc
      _ = 2*|spectralRemoteReal (Y t) e| := by rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2*(4*‖Y t‖*‖e‖) := mul_le_mul_of_nonneg_left (spectralRemoteReal_bound _ _) (by norm_num)
      _ ≤ 2*(4*‖Y t‖*(C*‖Y t‖)) := by gcongr
      _ = 8*C*‖Y t‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (spectralRemoteEnergy_lower _) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteLeadingSkew
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual remote leading root matrix is skew in all four coordinates. -/

namespace DefocusingNLS

theorem spectralRemoteLeadingOperator_skew (c : Fin 2 → ℝ) (t : ℝ) (z : SpectralRemoteSpace) :
    spectralRemoteLeadingOperator c t z = spectralRemoteSkew (spectralRemoteLeadingFrequency c t) z := by
  rw [spectralRemoteLeadingOperator_eq,spectralRemote_diagonal_operator]
  simp only [smul_apply,ContinuousLinearMap.coe_prodMap']
  dsimp only [Prod.map,spectralRemoteSkew,spectralRemoteLeadingFrequency,spectralRemoteDiagonalRoot,
    homogeneousSpectralLocalizationRemoteRoot]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [homogeneousDiagonal_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_ofNat] <;> norm_num <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteCoordinateBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coordinate norms and the real-part bound for the scalar incoming equation. -/

namespace DefocusingNLS

theorem spectralRemoteCoordinate_norm_le (i : SpectralRemoteIndex) (z : SpectralRemoteSpace) :
    ‖spectralRemoteCoordinate i z‖ ≤ ‖z‖ := by
  rw [spectralRemoteCoordinate_apply,spectralRemoteBasis_repr]
  split_ifs
  · exact (norm_fst_le z.1).trans (norm_fst_le z)
  · exact (norm_snd_le z.1).trans (norm_fst_le z)
  · exact (norm_fst_le z.2).trans (norm_snd_le z)
  · exact (norm_snd_le z.2).trans (norm_snd_le z)

theorem spectralRemoteBasis_norm (i : SpectralRemoteIndex) : ‖spectralRemoteBasis i‖ = 1 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [spectralRemoteBasis,spectralRemoteIndexEquiv,Module.Basis.prod_apply]

theorem spectralRemoteOperatorMatrix_entry (A : SpectralRemoteOperator)
    (i j : SpectralRemoteIndex) :
    spectralRemoteOperatorMatrix A i j = spectralRemoteCoordinate i (A (spectralRemoteBasis j)) := by
  rw [← spectralRemoteMatrixOperator_inverse A,spectralRemoteMatrixOperator_coordinate]
  simp only [spectralRemoteCoordinate_apply,Module.Basis.repr_self, Finsupp.single_apply]
  simp [spectralRemoteOperatorMatrix_inverse]

theorem spectralRemoteOperatorMatrix_entry_bound (A : SpectralRemoteOperator)
    (i j : SpectralRemoteIndex) : ‖spectralRemoteOperatorMatrix A i j‖ ≤ ‖A‖ := by
  rw [spectralRemoteOperatorMatrix_entry]
  exact (spectralRemoteCoordinate_norm_le i _).trans
    ((A.le_opNorm _).trans_eq (by rw [spectralRemoteBasis_norm,mul_one]))

theorem spectralRemote_incoming_coefficient_re (c : Fin 2 → ℝ) (t : ℝ)
    (A : SpectralRemoteOperator) (i : SpectralRemoteIndex) :
    |(((Real.exp t : ℂ)^2*spectralRemoteDiagonalRoot c i+
      spectralRemoteOperatorMatrix A i i) : ℂ).re| ≤ ‖A‖ := by
  have hzero : (((Real.exp t : ℂ)^2*spectralRemoteDiagonalRoot c i) : ℂ).re = 0 := by
    rw [← Complex.ofReal_pow]
    simp only [spectralRemoteDiagonalRoot,homogeneousSpectralLocalizationRemoteRoot,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add]
  rw [Complex.add_re,hzero,zero_add]
  exact (Complex.abs_re_le_norm _).trans (spectralRemoteOperatorMatrix_entry_bound A i i)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteTerminal
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A vanishing terminal coordinate and an exponentially integrable derivative
give the quantitative incoming estimate. Qualitative decay removes the
solution-dependent endpoint before the uniform bound is applied. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralRemote_terminal_bound (T alpha D : ℝ) (halpha : 0 < alpha)
    (g dg : ℝ → ℂ) (hdg : ContinuousOn dg (Ici T))
    (hderiv : ∀ t ∈ Ici T, HasDerivAt g (dg t) t)
    (hlim : Tendsto g atTop (𝓝 0))
    (hbound : ∀ t ∈ Ici T, ‖dg t‖ ≤ D*Real.exp (-alpha*t)) :
    ‖g T‖ ≤ D/alpha*Real.exp (-alpha*T) := by
  have hexp : IntegrableOn (fun t : ℝ => D*Real.exp (-alpha*t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos halpha) T).const_mul D
  have hmeas : AEStronglyMeasurable dg (volume.restrict (Ioi T)) :=
    (hdg.mono (Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hgi : IntegrableOn dg (Ioi T) := hexp.mono' hmeas (by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi T) measurableSet_Ioi] with t ht
    exact hbound t (mem_Ici.mpr (mem_Ioi.mp ht).le))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hgi hlim
  calc
    ‖g T‖ = ‖∫ t in Ioi T, dg t‖ := by rw [hFTC,zero_sub,norm_neg]
    _ ≤ ∫ t in Ioi T, D*Real.exp (-alpha*t) := by
      apply norm_integral_le_of_norm_le hexp
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi T) measurableSet_Ioi] with t ht
      exact hbound t (mem_Ici.mpr (mem_Ioi.mp ht).le)
    _ = D/alpha*Real.exp (-alpha*T) := by
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos halpha)]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIntegratingFactor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar integrating factor for an incoming coordinate. Only the real
part of the coefficient enters its norm, so the large imaginary root costs
no power in this estimate. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRemoteIntegratingFactor_base (T : ℝ) (b : ℝ → ℂ) :
    spectralRemoteIntegratingFactor T b T = 1 := by
  simp [spectralRemoteIntegratingFactor]

theorem spectralRemoteIntegratingFactor_deriv (L T t : ℝ) (hLT : L < T) (ht : T ≤ t)
    (b : ℝ → ℂ) (hb : ContinuousOn b (Ioi L)) :
    HasDerivAt (spectralRemoteIntegratingFactor T b)
      (-b t*spectralRemoteIntegratingFactor T b t) t := by
  have htt : t ∈ Ioi L := lt_of_lt_of_le hLT ht
  have hi : IntervalIntegrable b volume T t :=
    (hb.mono (fun u hu => lt_of_lt_of_le hLT hu.1)).intervalIntegrable_of_Icc ht
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hb.stronglyMeasurableAtFilter isOpen_Ioi t htt)
    (hb.continuousAt (Ioi_mem_nhds htt))
  refine hd.neg.cexp.congr_deriv (Eq.symm ?_)
  · exact mul_comm _ _

theorem spectralRemoteIntegratingFactor_equation (L T t : ℝ) (hLT : L < T) (ht : T ≤ t)
    (b y f : ℝ → ℂ) (hb : ContinuousOn b (Ioi L))
    (hy : HasDerivAt y (b t*y t+f t) t) :
    HasDerivAt (fun u => spectralRemoteIntegratingFactor T b u*y u)
      (spectralRemoteIntegratingFactor T b t*f t) t := by
  apply ((spectralRemoteIntegratingFactor_deriv L T t hLT ht b hb).mul hy).congr_deriv
  ring

theorem spectralRemoteIntegratingFactor_bound (L T t C : ℝ) (hLT : L < T) (ht : T ≤ t)
    (b : ℝ → ℂ) (hb : ContinuousOn b (Ioi L))
    (hbound : ∀ u ∈ Ioi L, |(b u).re| ≤ C) :
    ‖spectralRemoteIntegratingFactor T b t‖ ≤ Real.exp (C*(t-T)) := by
  have hi : IntervalIntegrable b volume T t :=
    (hb.mono (fun u hu => lt_of_lt_of_le hLT hu.1)).intervalIntegrable_of_Icc ht
  have hlower : -C*(t-T) ≤ (∫ u in T..t, b u).re := by
    have hre : (∫ u in T..t, b u).re = ∫ u in T..t, (b u).re :=
      (intervalIntegral.intervalIntegral_re hi).symm
    rw [hre]
    have hirc : IntervalIntegrable (fun u => (b u).re) volume T t :=
      (Complex.continuous_re.comp_continuousOn
        (hb.mono (fun u hu => lt_of_lt_of_le hLT hu.1))).intervalIntegrable_of_Icc ht
    have hh := intervalIntegral.integral_mono_on ht intervalIntegrable_const hirc
      (fun u hu => (abs_le.mp (hbound u (lt_of_lt_of_le hLT hu.1))).1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm] using hh
  rw [spectralRemoteIntegratingFactor, Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.mpr (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration from infinity gives the small incoming component. The
exponent of the solution bound is fixed before the decay order is chosen. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_incoming_terminal (L T C m A M : ℝ)
    (hLT : L < T) (hgap : 5*C < m)
    (b y f : ℝ → ℂ) (hb : ContinuousOn b (Ioi L)) (hf : ContinuousOn f (Ici T))
    (hbnd : ∀ t ∈ Ioi L, |(b t).re| ≤ C)
    (hy : ∀ t ∈ Ici T, HasDerivAt y (b t*y t+f t) t)
    (hlim : Tendsto (fun t => spectralRemoteIntegratingFactor T b t*y t) atTop (𝓝 0))
    (hforcing : ∀ t ∈ Ici T,
      ‖f t‖ ≤ A*M*Real.exp (4*C*(t-T))*Real.exp (-m*t)) :
    ‖y T‖ ≤ A*M/(m-5*C)*Real.exp (-m*T) := by
  let mu := spectralRemoteIntegratingFactor T b
  have hmu : ContinuousOn mu (Ici T) := by
    intro t ht
    exact (spectralRemoteIntegratingFactor_deriv L T t hLT ht b hb).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivAt (fun u => mu u*y u) (mu t*f t) t :=
    spectralRemoteIntegratingFactor_equation L T t hLT ht b y f hb (hy t ht)
  have hbound (t : ℝ) (ht : t ∈ Ici T) :
      ‖mu t*f t‖ ≤ A*M*Real.exp (-5*C*T)*Real.exp (-(m-5*C)*t) := by
    rw [norm_mul]
    calc
      _ ≤ Real.exp (C*(t-T))*‖f t‖ := mul_le_mul_of_nonneg_right
        (spectralRemoteIntegratingFactor_bound L T t C hLT ht b hb hbnd) (norm_nonneg _)
      _ ≤ Real.exp (C*(t-T))*(A*M*Real.exp (4*C*(t-T))*Real.exp (-m*t)) :=
        mul_le_mul_of_nonneg_left (hforcing t ht) (Real.exp_pos _).le
      _ = A*M*Real.exp (-5*C*T)*Real.exp (-(m-5*C)*t) := by
        calc
          _ = A*M*(Real.exp (C*(t-T))*Real.exp (4*C*(t-T))*Real.exp (-m*t)) := by ring
          _ = A*M*(Real.exp (-5*C*T)*Real.exp (-(m-5*C)*t)) := by
            rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
            congr 2
            ring
          _ = _ := by ring
  have hh := spectralRemote_terminal_bound T (m-5*C) (A*M*Real.exp (-5*C*T))
    (sub_pos.mpr hgap) (fun t => mu t*y t) (fun t => mu t*f t)
    (hmu.mul hf) hderiv hlim hbound
  have hbase : mu T = 1 := spectralRemoteIntegratingFactor_base T b
  rw [hbase,one_mul] at hh
  apply hh.trans_eq
  calc
    _ = A*M/(m-5*C)*(Real.exp (-5*C*T)*Real.exp (-(m-5*C)*T)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem spectralRemote_integrating_factor_limit (L T C sigma : ℝ) (hLT : L < T)
    (b y : ℝ → ℂ) (hb : ContinuousOn b (Ioi L))
    (hbnd : ∀ t ∈ Ioi L, |(b t).re| ≤ C)
    (hy : HasLogJetBound sigma y) (hdecay : C+sigma < 0) :
    Tendsto (fun t => spectralRemoteIntegratingFactor T b t*y t) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := hy.bound 0
  have hexp : Tendsto (fun t : ℝ => Real.exp ((C+sigma)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hdecay).2 tendsto_id)
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hexp.const_mul (K*Real.exp (-C*T)))
  filter_upwards [hbound,eventually_ge_atTop T] with t ht htT
  rw [norm_mul]
  simp only [iteratedDeriv_zero] at ht
  calc
    _ ≤ Real.exp (C*(t-T))*(K*Real.exp (sigma*t)) :=
      mul_le_mul (spectralRemoteIntegratingFactor_bound L T t C hLT htT b hb hbnd) ht
        (norm_nonneg _) (Real.exp_pos _).le
    _ = K*Real.exp (-C*T)*Real.exp ((C+sigma)*t) := by
      calc
        _ = K*(Real.exp (C*(t-T))*Real.exp (sigma*t)) := by ring
        _ = K*(Real.exp (-C*T)*Real.exp ((C+sigma)*t)) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 2
          ring
        _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePowerBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform propagation in logarithmic radius; the large skew leading coefficient does not enter. -/

open Set
namespace DefocusingNLS

theorem spectralRemote_energy_growth
    (Y e : ℝ → SpectralRemoteSpace) (omega : ℝ → SpectralRemoteIndex → ℝ)
    (s t C : ℝ) (hst : s ≤ t) (hC : 0 ≤ C)
    (hY : ∀ u ∈ Icc s t, HasDerivAt Y (spectralRemoteSkew (omega u) (Y u)+e u) u)
    (he : ∀ u ∈ Icc s t, ‖e u‖ ≤ C*‖Y u‖) :
    spectralRemoteEnergy (Y t) ≤ spectralRemoteEnergy (Y s)*Real.exp (8*C*(t-s)) := by
  let E := fun u => spectralRemoteEnergy (Y u)
  let D := fun u => 2*spectralRemoteReal (Y u) (e u)
  have hd (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt E (D u) u ∧ |D u| ≤ 8*C*E u :=
    spectralRemoteEnergy_skew_bound Y (e u) (omega u) u C hC (hY u hu) (he u hu)
  have hcont : ContinuousOn E (Icc s t) := fun u hu => (hd u hu).1.continuousAt.continuousWithinAt
  have hnorm : ∀ u, ‖E u‖ = E u := fun u => Real.norm_of_nonneg (spectralRemoteEnergy_nonneg (Y u))
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := E) (f' := D)
    (δ := E s) (K := 8*C) (ε := 0) hcont
    (fun u hu => (hd u ⟨hu.1,hu.2.le⟩).1.hasDerivWithinAt)
    (by rw [hnorm])
    (fun u hu => by simpa only [Real.norm_eq_abs,hnorm,add_zero] using (hd u ⟨hu.1,hu.2.le⟩).2)
    t ⟨hst,le_rfl⟩
  simpa only [hnorm,gronwallBound_ε0] using hb

theorem spectralRemote_norm_growth
    (Y e : ℝ → SpectralRemoteSpace) (omega : ℝ → SpectralRemoteIndex → ℝ)
    (s t C : ℝ) (hst : s ≤ t) (hC : 0 ≤ C)
    (hY : ∀ u ∈ Icc s t, HasDerivAt Y (spectralRemoteSkew (omega u) (Y u)+e u) u)
    (he : ∀ u ∈ Icc s t, ‖e u‖ ≤ C*‖Y u‖) :
    ‖Y t‖ ≤ 2*Real.exp (4*C*(t-s))*‖Y s‖ := by
  have hg := spectralRemote_energy_growth Y e omega s t C hst hC hY he
  have hupper := spectralRemoteEnergy_upper (Y s)
  have hlower := spectralRemoteEnergy_lower (Y t)
  have hexp : Real.exp (8*C*(t-s)) = (Real.exp (4*C*(t-s)))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hg
  have he0 := Real.exp_pos (4*C*(t-s))
  have hh := mul_le_mul_of_nonneg_right hupper (sq_nonneg (Real.exp (4*C*(t-s))))
  apply (sq_le_sq₀ (norm_nonneg (Y t)) (by positivity)).mp
  exact hlower.trans (hg.trans (hh.trans_eq (by ring)))

theorem spectralRemote_norm_growth_reverse
    (Y e : ℝ → SpectralRemoteSpace) (omega : ℝ → SpectralRemoteIndex → ℝ)
    (s t C : ℝ) (hst : s ≤ t) (hC : 0 ≤ C)
    (hY : ∀ u ∈ Icc s t, HasDerivAt Y (spectralRemoteSkew (omega u) (Y u)+e u) u)
    (he : ∀ u ∈ Icc s t, ‖e u‖ ≤ C*‖Y u‖) :
    ‖Y s‖ ≤ 2*Real.exp (4*C*(t-s))*‖Y t‖ := by
  have hmem (u : ℝ) (hu : u ∈ Icc (-t) (-s)) : -u ∈ Icc s t := by
    constructor <;> linarith [hu.1,hu.2]
  have hd (u : ℝ) (hu : u ∈ Icc (-t) (-s)) :
      HasDerivAt (fun x => Y (-x))
        (spectralRemoteSkew (fun i => -omega (-u) i) (Y (-u)) + -e (-u)) u := by
    have hh := (hY (-u) (hmem u hu)).scomp u (hasDerivAt_neg u)
    refine hh.congr_deriv (Eq.symm ?_)
    · simp only [spectralRemoteSkew,neg_smul,one_smul,neg_add_rev,Prod.neg_mk,
        Complex.ofReal_neg,mul_neg,neg_mul]
      abel
  have hb (u : ℝ) (hu : u ∈ Icc (-t) (-s)) : ‖-e (-u)‖ ≤ C*‖Y (-u)‖ := by
    simpa only [norm_neg] using he (-u) (hmem u hu)
  have hh := spectralRemote_norm_growth (fun u => Y (-u)) (fun u => -e (-u))
    (fun u i => -omega (-u) i) (-t) (-s) C (by linarith) hC hd hb
  simpa only [neg_neg,neg_sub_neg] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootPropagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform forward and backward propagation for the actual root equation. -/

open Set
namespace DefocusingNLS

theorem spectralRemote_root_propagation
    (c : ℝ → Fin 2 → ℝ) (B : ℝ → SpectralRemoteOperator) (Y : ℝ → SpectralRemoteSpace)
    (s t C : ℝ) (hst : s ≤ t) (hC : 0 ≤ C)
    (hY : ∀ u ∈ Icc s t, HasDerivAt Y ((spectralRemoteLeadingOperator (c u) u+B u) (Y u)) u)
    (hB : ∀ u ∈ Icc s t, ‖B u‖ ≤ C) :
    ‖Y t‖ ≤ 2*Real.exp (4*C*(t-s))*‖Y s‖ ∧
      ‖Y s‖ ≤ 2*Real.exp (4*C*(t-s))*‖Y t‖ := by
  let e := fun u => B u (Y u)
  let omega := fun u => spectralRemoteLeadingFrequency (c u) u
  have hd (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt Y (spectralRemoteSkew (omega u) (Y u)+e u) u := by
    simpa only [add_apply,spectralRemoteLeadingOperator_skew] using hY u hu
  have he (u : ℝ) (hu : u ∈ Icc s t) : ‖e u‖ ≤ C*‖Y u‖ :=
    ((B u).le_opNorm (Y u)).trans (mul_le_mul_of_nonneg_right (hB u hu) (norm_nonneg _))
  exact ⟨spectralRemote_norm_growth Y e omega s t C hst hC hd he,
    spectralRemote_norm_growth_reverse Y e omega s t C hst hC hd he⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The terminal integral applied to the actual four-coordinate root system. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_incoming_estimate
    (L T C m K sigma : ℝ) (hLT : L < T) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgap : 5*C < m) (hdecay : C+sigma < 0)
    (c : ℝ → Fin 2 → ℝ) (A R : ℝ → SpectralRemoteOperator) (Y : ℝ → SpectralRemoteSpace)
    (hc : ContinuousOn c (Ioi L)) (hA : ContinuousOn A (Ioi L)) (hR : ContinuousOn R (Ioi L))
    (hblock : ∀ t ∈ Ioi L, spectralRemoteBlockOperator (A t) = A t)
    (hAb : ∀ t ∈ Ioi L, ‖A t‖ ≤ C) (hAR : ∀ t ∈ Ioi L, ‖A t+R t‖ ≤ C)
    (hRb : ∀ t ∈ Ioi L, ‖R t‖ ≤ K*Real.exp (-m*t))
    (hY : ∀ t ∈ Ioi L,
      HasDerivAt Y ((spectralRemoteLeadingOperator (c t) t+A t+R t) (Y t)) t)
    (i : SpectralRemoteIndex) (hi : i.2 = 1)
    (hyi : HasLogJetBound sigma (fun t => spectralRemoteCoordinate i (Y t))) :
    ‖spectralRemoteCoordinate i (Y T)‖ ≤
      2*K/(m-5*C)*Real.exp (-m*T)*‖Y T‖ := by
  let b := spectralRemoteScalarCoefficient c A i
  let y := fun t => spectralRemoteCoordinate i (Y t)
  let f := fun t => spectralRemoteCoordinate i (R t (Y t))
  have hYc : ContinuousOn Y (Ioi L) := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Ioi L) :=
    (spectralRemoteCoordinate i).continuous.comp_continuousOn (hR.clm_apply hYc)
  have hbc : ContinuousOn b (Ioi L) := by
    have he : ContinuousOn (fun t => spectralRemoteOperatorMatrix (A t) i i) (Ioi L) := by
      simp_rw [spectralRemoteOperatorMatrix_entry]
      exact (spectralRemoteCoordinate i).continuous.comp_continuousOn
        (hA.clm_apply continuousOn_const)
    exact ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn.pow 2 |>.mul
      ((spectralRemote_diagonal_root_continuous i).comp_continuousOn hc)).add he
  have hbnd (t : ℝ) (ht : t ∈ Ioi L) : |(b t).re| ≤ C :=
    (spectralRemote_incoming_coefficient_re (c t) t (A t) i).trans (hAb t ht)
  have hy (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt y (b t*y t+f t) t :=
    spectralRemote_incoming_equation Y (c t) (A t) (R t) i hi
      (hblock t (lt_of_lt_of_le hLT ht)) t (hY t (lt_of_lt_of_le hLT ht))
  have hforcing (t : ℝ) (ht : t ∈ Ici T) :
      ‖f t‖ ≤ (2*K)*‖Y T‖*Real.exp (4*C*(t-T))*Real.exp (-m*t) := by
    have hp := (spectralRemote_root_propagation c (fun u => A u+R u) Y T t C ht hC
      (fun u hu => by simpa only [add_assoc] using hY u (lt_of_lt_of_le hLT hu.1))
      (fun u hu => hAR u (lt_of_lt_of_le hLT hu.1))).1
    calc
      _ ≤ ‖R t (Y t)‖ := spectralRemoteCoordinate_norm_le i _
      _ ≤ ‖R t‖*‖Y t‖ := (R t).le_opNorm _
      _ ≤ (K*Real.exp (-m*t))*(2*Real.exp (4*C*(t-T))*‖Y T‖) :=
        mul_le_mul (hRb t (lt_of_lt_of_le hLT ht)) hp (norm_nonneg _)
          (mul_nonneg hK (Real.exp_pos _).le)
      _ = _ := by ring
  have hh := spectralRemote_incoming_terminal L T C m (2*K) ‖Y T‖ hLT hgap b y f hbc
    (hfc.mono (fun _ ht => lt_of_lt_of_le hLT ht)) hbnd hy
    (spectralRemote_integrating_factor_limit L T C sigma hLT b y hbc hbnd hyi hdecay) hforcing
  exact hh.trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The large incoming root never vanishes; its inverse is an order-zero
symbol. No gap between the two outgoing roots is needed. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_incoming_root_bound (c : Fin 2 → ℝ) (i : SpectralRemoteIndex)
    (hi : i.2 = 1) (hc : ∀ k, |c k| ≤ 1/32) :
    3/8 ≤ ‖spectralRemoteDiagonalRoot c i‖ := by
  have hs : ((if i.1 = 0 then 1 else -1) : ℝ)^2 = 1 := by split_ifs <;> norm_num
  simpa only [spectralRemoteDiagonalRoot,hi,show (1 : Fin 2) ≠ 0 by decide,ite_false, if_false] using
    (spectralRemote_root_branch_bounds _ _ hs (hc i.1)).2

theorem spectralRemote_incoming_inverse_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (i : SpectralRemoteIndex) (hi : i.2 = 1) :
    HasUniformLogJetBound L 0 (fun n t => (spectralRemoteDiagonalRoot (c n t) i)⁻¹) := by
  let C : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1/32)
  let O : Set (Fin 2 → ℝ) := spectralRemoteRootDomain ∩
    {x | spectralRemoteDiagonalRoot x i ≠ 0}
  have hO : IsOpen O := spectralRemoteRootDomain_open.inter
    (isOpen_ne_fun (spectralRemote_diagonal_root_continuous i) continuous_const)
  have hCO : C ⊆ O := by
    intro x hx
    have hn : ‖x‖ ≤ 1/32 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    have hb (k : Fin 2) : |x k| ≤ 1/32 :=
      (show |x k| ≤ ‖x‖ from norm_le_pi_norm x k).trans hn
    refine ⟨fun k => (le_abs_self _).trans_lt ((hb k).trans_lt (by norm_num)),?_⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/8)
      (spectralRemote_incoming_root_bound x i hi hb))
  have hg : ContDiffOn ℝ ∞ (fun x => (spectralRemoteDiagonalRoot x i)⁻¹) O :=
    ((spectralRemote_diagonal_root_smooth i).mono inter_subset_left).inv (fun _ hx => hx.2)
  apply spectralRemote_uniform_compact_comp hO (isCompact_closedBall 0 (1/32)) hCO hg hc
  filter_upwards [hsmall] with n hn
  intro t ht
  change dist (c n t) 0 ≤ 1/32
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)).mpr
    (fun k => by simpa only [Real.norm_eq_abs] using hn t ht k)

theorem spectralRemote_incoming_inverse_single (c : ℝ → Fin 2 → ℝ)
    (hc : HasLogJetBound 0 c) (hsmall : ∀ᶠ t in atTop, ∀ k, |c t k| ≤ 1/32)
    (i : SpectralRemoteIndex) (hi : i.2 = 1) :
    HasLogJetBound 0 (fun t => (spectralRemoteDiagonalRoot (c t) i)⁻¹) := by
  have hL : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨S,hS⟩ := eventually_atTop.mp hsmall
  have hs : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioi (n : ℝ), ∀ k, |c t k| ≤ 1/32 := by
    filter_upwards [hL.eventually (eventually_ge_atTop S)] with n hn
    intro t ht
    exact hS t (hn.trans ht.le)
  exact (spectralRemote_incoming_inverse_symbol
    (HasUniformLogJetBound.of_single hc hL) hs i hi).to_single

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteIncomingBootstrap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The incoming ODE improves an outgoing symbol by two powers per step.
This proves the vanishing terminal condition used by the integral estimate. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_incoming_bootstrap (sigma : ℝ) (m : ℕ)
    (c : ℝ → Fin 2 → ℝ) (A R : ℝ → SpectralRemoteOperator) (Y : ℝ → SpectralRemoteSpace)
    (hc : HasLogJetBound 0 c) (hA : HasLogJetBound 0 A)
    (hR : HasLogJetBound (-2*(m : ℝ)) R) (hY : HasLogJetBound sigma Y)
    (hsmall : ∀ᶠ t in atTop, ∀ k, |c t k| ≤ 1/32)
    (hblock : ∀ᶠ t in atTop, spectralRemoteBlockOperator (A t) = A t)
    (hode : ∀ᶠ t in atTop,
      HasDerivAt Y ((spectralRemoteLeadingOperator (c t) t+A t+R t) (Y t)) t)
    (i : SpectralRemoteIndex) (hi : i.2 = 1) :
    HasLogJetBound (sigma-2*(m : ℝ)) (fun t => spectralRemoteCoordinate i (Y t)) := by
  let y := fun t => spectralRemoteCoordinate i (Y t)
  let b := fun t => spectralRemoteOperatorMatrix (A t) i i
  let f := fun t => spectralRemoteCoordinate i (R t (Y t))
  let a := fun t => (spectralRemoteDiagonalRoot (c t) i)⁻¹
  let scalar := (spectralRemoteCoordinate i).restrictScalars ℝ
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ SpectralRemoteSpace SpectralRemoteSpace ℝ ℝ
  have hy : HasLogJetBound sigma y := hY.map scalar
  have hb : HasLogJetBound 0 b := by
    have hh := ((hA.map restrict).apply (HasLogJetBound.const (spectralRemoteBasis i))).map scalar
    simp only [zero_add] at hh
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    exact spectralRemoteOperatorMatrix_entry (A t) i i
  have hf : HasLogJetBound (sigma-2*(m : ℝ)) f := by
    have hh := ((hR.map restrict).apply hY).map scalar
    convert hh using 1
    · ring
    · rfl
  have ha : HasLogJetBound 0 a := spectralRemote_incoming_inverse_single c hc hsmall i hi
  have hsolve : ∀ᶠ t in atTop, y t = (Real.exp (-2*t) : ℂ)*a t*(deriv y t-b t*y t-f t) := by
    filter_upwards [hsmall,hblock,hode] with t ht hb hyt
    have hd := (spectralRemote_incoming_equation Y (c t) (A t) (R t) i hi hb t hyt).deriv
    have hroot : spectralRemoteDiagonalRoot (c t) i ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/8) (spectralRemote_incoming_root_bound (c t) i hi ht))
    have he2 : (Real.exp (-2*t) : ℂ) = ((Real.exp t : ℂ)^2)⁻¹ := by
      norm_cast
      rw [← Real.exp_nat_mul,← Real.exp_neg]
      congr 1
      norm_num
    have hexp : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
    change deriv y t = _ at hd
    dsimp only [a,b,f,y] at hd ⊢
    rw [he2,hd]
    field_simp [hroot,hexp]
    ring
  exact spectralRemote_incoming_iterate sigma (sigma-2*(m : ℝ)) m a b f y ha hb hf hy hsolve le_rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteOutgoingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full incoming two-vector is small for an outgoing solution. Its
qualitative terminal condition is derived by the finite incoming bootstrap. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_outgoing_incoming_bound
    (L T C K sigma : ℝ) (m : ℕ) (hLT : L < T) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgap : 5*C < 2*(m : ℝ)) (hdecay : C+(sigma-2*(m : ℝ)) < 0)
    (c : ℝ → Fin 2 → ℝ) (A R : ℝ → SpectralRemoteOperator) (Y : ℝ → SpectralRemoteSpace)
    (hc : HasLogJetBound 0 c) (hA : HasLogJetBound 0 A)
    (hR : HasLogJetBound (-2*(m : ℝ)) R) (hY : HasLogJetBound sigma Y)
    (hcc : ContinuousOn c (Ioi L)) (hAc : ContinuousOn A (Ioi L)) (hRc : ContinuousOn R (Ioi L))
    (hsmall : ∀ t ∈ Ioi L, ∀ k, |c t k| ≤ 1/32)
    (hblock : ∀ t ∈ Ioi L, spectralRemoteBlockOperator (A t) = A t)
    (hAb : ∀ t ∈ Ioi L, ‖A t‖ ≤ C) (hAR : ∀ t ∈ Ioi L, ‖A t+R t‖ ≤ C)
    (hRb : ∀ t ∈ Ioi L, ‖R t‖ ≤ K*Real.exp (-2*(m : ℝ)*t))
    (hode : ∀ t ∈ Ioi L,
      HasDerivAt Y ((spectralRemoteLeadingOperator (c t) t+A t+R t) (Y t)) t) :
    ‖spectralPhysicalDerivativeMap (Y T)‖ ≤
      (2*K/(2*(m : ℝ)-5*C)*Real.exp (-2*(m : ℝ)*T))*‖Y T‖ := by
  have hb (i : SpectralRemoteIndex) (hi : i.2 = 1) :
      ‖spectralRemoteCoordinate i (Y T)‖ ≤
        2*K/(2*(m : ℝ)-5*C)*Real.exp (-2*(m : ℝ)*T)*‖Y T‖ := by
    have hyi := spectralRemote_incoming_bootstrap sigma m c A R Y hc hA hR hY
      ((eventually_gt_atTop L).mono (fun t ht => hsmall t ht))
      ((eventually_gt_atTop L).mono (fun t ht => hblock t ht))
      ((eventually_gt_atTop L).mono (fun t ht => hode t ht)) i hi
    have hh := spectralRemote_incoming_estimate L T C (2*(m : ℝ)) K
      (sigma-2*(m : ℝ)) hLT hC hK hgap hdecay c A R Y hcc hAc hRc hblock
      hAb hAR (by simpa only [neg_mul] using hRb) hode i hi hyi
    simpa only [neg_mul] using hh
  have hp := hb (0,1) rfl
  have hm := hb (1,1) rfl
  change max ‖(Y T).1.2‖ ‖(Y T).2.2‖ ≤ _
  apply max_le
  · simpa only [spectralRemoteCoordinate_apply,spectralRemoteBasis_repr,Prod.fst,Prod.snd,
      ite_true, if_true,ite_false, if_false,show (1 : Fin 2) ≠ 0 by decide] using hp
  · simpa only [spectralRemoteCoordinate_apply,spectralRemoteBasis_repr,Prod.fst,Prod.snd,
      ite_true, if_true,ite_false, if_false,show (1 : Fin 2) ≠ 0 by decide] using hm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteUniformIncoming
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform incoming smallness on escaping half-lines. The decay exponent
and the reduction order are fixed before the parameter tends to infinity. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_uniform_incoming
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (C sigma : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hgap : 5*C < 2*(m : ℝ))
    (hdecay : C+(sigma-2*(m : ℝ)) < 0)
    (c : ℕ → ℝ → Fin 2 → ℝ) (A R : ℕ → ℝ → SpectralRemoteOperator)
    (Y : ℕ → ℝ → SpectralRemoteSpace)
    (hc : HasUniformLogJetBound L 0 c) (hA : HasUniformLogJetBound L 0 A)
    (hR : HasUniformLogJetBound L (-2*(m : ℝ)) R)
    (hci : ∀ᶠ n in atTop, HasLogJetBound 0 (c n))
    (hAi : ∀ᶠ n in atTop, HasLogJetBound 0 (A n))
    (hRi : ∀ᶠ n in atTop, HasLogJetBound (-2*(m : ℝ)) (R n))
    (hYi : ∀ᶠ n in atTop, HasLogJetBound sigma (Y n))
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ k, |c n t k| ≤ 1/32)
    (hblock : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), spectralRemoteBlockOperator (A n t) = A n t)
    (hAb : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖A n t‖ ≤ C)
    (hAR : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖A n t+R n t‖ ≤ C)
    (hode : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      HasDerivAt (Y n) ((spectralRemoteLeadingOperator (c n t) t+A n t+R n t) (Y n t)) t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ T ∈ Ioi (L n),
      ‖spectralPhysicalDerivativeMap (Y n T)‖ ≤ K*Real.exp (-2*T)*‖Y n T‖ := by
  obtain ⟨D,hD,hDb⟩ := hR.bound 0
  let K := 2*D/(2*(m : ℝ)-5*C)
  have hK : 0 ≤ K := div_nonneg (by positivity) (sub_pos.mpr hgap).le
  refine ⟨K,hK,?_⟩
  filter_upwards [hc.smooth,hA.smooth,hR.smooth,hci,hAi,hRi,hYi,hsmall,hblock,hAb,hAR,hode,
    hDb,hL.eventually (eventually_ge_atTop (0 : ℝ))] with n hcs hAs hRs hcin hAin hRin
      hYin hcn hbn hAn hARn hYn hRn hLn
  intro T hT
  have hbR : ∀ t ∈ Ioi (L n), ‖R n t‖ ≤ D*Real.exp (-2*(m : ℝ)*t) := by
    simpa only [iteratedDeriv_zero] using hRn
  have hh := spectralRemote_outgoing_incoming_bound (L n) T C D sigma m hT hC hD
    hgap hdecay (c n) (A n) (R n) (Y n) hcin hAin hRin hYin
    hcs.continuousOn hAs.continuousOn hRs.continuousOn hcn hbn hAn hARn hbR hYn
  apply hh.trans
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he : Real.exp (-2*(m : ℝ)*T) ≤ Real.exp (-2*T) :=
    Real.exp_le_exp.mpr (by nlinarith [hLn.trans hT.le])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) (norm_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemotePhysicalIncoming
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform incoming smallness for the actual reduced physical solution.
The reduction order is chosen after the bounded-part exponent and before
discarding any further parameter indices. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_physical_incoming
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (sigma : ℝ)
    (c : ℕ → ℝ → Fin 2 → ℝ) (B : ℕ → ℝ → SpectralRemoteOperator)
    (Y : ℕ → ℝ → SpectralRemoteSpace)
    (hc : HasUniformLogJetBound L 0 c) (hB : HasUniformLogJetBound L 0 B)
    (hci : ∀ᶠ n in atTop, HasLogJetBound 0 (c n))
    (hBi : ∀ᶠ n in atTop, HasLogJetBound 0 (B n))
    (hYi : ∀ᶠ n in atTop, HasLogJetBound sigma (Y n))
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ k, |c n t k| ≤ 1/32)
    (hode : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      HasDerivAt (Y n) (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t)+B n t) (Y n t)) t) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ T ∈ Ioi (L n),
      ‖spectralPhysicalDerivativeMap (spectralRemotePhysicalReducedSolution c B Y m n T)‖ ≤
        K*Real.exp (-2*T)*‖spectralRemotePhysicalReducedSolution c B Y m n T‖ := by
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let S := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  let B' := spectralRemoteInitialRemainder c B
  have hB' := spectralRemote_initial_remainder_symbol hc hsmall hB
  obtain ⟨C,hC,hCb⟩ := spectralRemote_uniform_exponent hL B' hc hsmall hB'
  obtain ⟨m,hm⟩ := exists_nat_gt (5*C+|sigma|+1)
  generalize hqdef : m+1 = q
  have hq : 1 ≤ q := by omega
  have hgap : 5*C < 2*(q : ℝ) := by rw [← hqdef]; push_cast <;> nlinarith [abs_nonneg sigma]
  have hdecay : C+(sigma-2*(q : ℝ)) < 0 := by
    rw [← hqdef]
    push_cast
    nlinarith [le_abs_self sigma,abs_nonneg sigma]
  let d := spectralRemoteReductionData Lambda B' spectralRemoteBlockOperator S q
  let Z := spectralRemotePhysicalReducedSolution c B Y q
  have hCbq := hCb m
  rw [hqdef] at hCbq
  have hd := spectralRemote_root_reduction hL hc hsmall B' hB' q
  have hdi : ∀ᶠ n in atTop, HasLogJetBound 0 (d.1 n) ∧
      HasLogJetBound (-2*(q : ℝ)) (d.2 n) := by
    filter_upwards [hci,hBi,hsmall] with n hcn hBn hn
    have hs : ∀ᶠ t in atTop, ∀ k, |c n t k| ≤ 1/32 :=
      (eventually_gt_atTop (L n)).mono (fun t ht => hn t ht)
    have hBn' := (spectralRemote_initial_individual c B n hcn hBn hs).2.2
    have hdn := spectralRemote_root_reduction_single c B' q n hcn hBn' hs
    exact ⟨hdn.1,hdn.2.1⟩
  have hZi : ∀ᶠ n in atTop, HasLogJetBound sigma (Z n) := by
    filter_upwards [hci,hBi,hYi,hsmall] with n hcn hBn hYn hn
    exact spectralRemote_physical_reduced_individual c B Y q n sigma hcn hBn hYn
      ((eventually_gt_atTop (L n)).mono (fun t ht => hn t ht))
  have hZode : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      HasDerivAt (Z n) ((Lambda n t+d.1 n t+d.2 n t) (Z n t)) t := by
    filter_upwards [spectralRemote_physical_reduced_equation hL B Y hc hsmall hB q,hode]
      with n hn hYn
    intro t ht
    exact hn t ht (hYn t ht)
  have hblock : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      spectralRemoteBlockOperator (d.1 n t) = d.1 n t := by
    filter_upwards [hd.2.2.2.2] with n hn
    exact fun t ht => (hn t ht).1
  have hAb : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖d.1 n t‖ ≤ C := by
    filter_upwards [hCbq] with n hn
    exact fun t ht => (hn t ht).1
  have hAR : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖d.1 n t+d.2 n t‖ ≤ C := by
    filter_upwards [hCbq] with n hn
    exact fun t ht => (hn t ht).2
  obtain ⟨K,hK,hbound⟩ := spectralRemote_uniform_incoming hL C sigma q hC.le hq hgap hdecay
    c d.1 d.2 Z hc hd.1 hd.2.1 hci (hdi.mono (fun _ hn => hn.1))
    (hdi.mono (fun _ hn => hn.2)) hZi hsmall hblock hAb hAR hZode
  exact ⟨q,hq,K,hK,hbound⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteUniformRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform physical Robin data obtained from the remote ODE and outgoing
logarithmic symbols. No endpoint condition is assumed. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_uniform_robin
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (sigma : ℝ)
    (b eta omega : ℕ → ℝ) (c : ℕ → ℝ → Fin 2 → ℝ)
    (B : ℕ → ℝ → SpectralRemoteOperator) (Y : ℕ → ℝ → SpectralRemoteSpace)
    (hc : HasUniformLogJetBound L 0 c) (hB : HasUniformLogJetBound L 0 B)
    (hci : ∀ᶠ n in atTop, HasLogJetBound 0 (c n))
    (hBi : ∀ᶠ n in atTop, HasLogJetBound 0 (B n))
    (hYi : ∀ᶠ n in atTop, HasLogJetBound sigma (Y n))
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ k, |c n t k| ≤ 1/32)
    (hformula : ∀ n t, c n t = spectralRemoteEndpointCoefficient (omega n) (eta n) (Real.exp t))
    (hb : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1)
    (hode : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      HasDerivAt (Y n) (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c n t)+B n t) (Y n t)) t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      let q := spectralRemoteLiouvilleState (Real.exp t) (Y n t)
      ‖spectralPhysicalDerivativeMap q-
        homogeneousDiagonal
          (Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 (b n) (eta n) (omega n) (Real.exp t)) : ℂ))
          (-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) (b n) (eta n) (omega n) (Real.exp t)) : ℂ))
            (spectralPhysicalValueMap q)‖ ≤ A/(Real.exp t)*‖spectralPhysicalValueMap q‖ := by
  obtain ⟨m,_,I,hI,hinc⟩ := spectralRemote_physical_incoming hL sigma c B Y hc hB hci hBi hYi hsmall hode
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let S := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  let B' := spectralRemoteInitialRemainder c B
  let T := spectralRemoteReductionFrame Lambda B' spectralRemoteBlockOperator S m
  have hd := spectralRemote_root_reduction hL hc hsmall B'
    (spectralRemote_initial_remainder_symbol hc hsmall hB) m
  obtain ⟨D,hD,hDb⟩ := hd.2.2.1.bound 0
  let K := max D I
  have hK : 0 ≤ K := hD.trans (le_max_left _ _)
  have he : Tendsto (fun n => K*Real.exp (-2*L n)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2 hL)
    simpa only [mul_zero,Function.comp_def] using hh.const_mul K
  refine ⟨8*K+22,by positivity,?_⟩
  filter_upwards [hinc,hDb,hd.2.2.2.2,hsmall,hb,
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/6)),
    hL.eventually (eventually_ge_atTop (Real.log 8))] with n hin hDn hun hcn hbn hsmalln hLn
  intro t ht
  have hEt : (8 : ℝ) ≤ Real.exp t := by
    calc
      8 = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (hLn.trans ht.le)
  have hEs : K/(Real.exp t)^2 ≤ 1/6 := by
    rw [spectralRemote_exp_inv_sq]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.le (by norm_num : (-2 : ℝ) ≤ 0))) hK).trans hsmalln.le
  have hTb : ‖T n t-1‖ ≤ K/(Real.exp t)^2 := by
    rw [spectralRemote_exp_inv_sq]
    have hh := hDn t ht
    simp only [iteratedDeriv_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left D I) (Real.exp_pos _).le)
  have hcE := hformula n t
  have hcp : |omega n/(Real.exp t)^2+eta n/(Real.exp t)^4| ≤ 1/32 := by
    have hh := hcn t ht 0
    rw [hcE] at hh
    exact hh
  have hcm : |-omega n/(Real.exp t)^2+eta n/(Real.exp t)^4| ≤ 1/32 := by
    have hh := hcn t ht 1
    rw [hcE] at hh
    exact hh
  have hZ : spectralRemotePhysicalReducedSolution c B Y m n t =
      Ring.inverse (T n t) (Ring.inverse (spectralRemoteInitialFrame
        (spectralRemoteEndpointCoefficient (omega n) (eta n) (Real.exp t))) (Y n t)) := by
    change Ring.inverse (T n t) (Ring.inverse (spectralRemoteInitialFrame (c n t)) (Y n t)) = _
    rw [hcE]
  have hi := hin t ht
  have hi' : ‖spectralPhysicalDerivativeMap
      (Ring.inverse (T n t) (Ring.inverse (spectralRemoteInitialFrame
        (spectralRemoteEndpointCoefficient (omega n) (eta n) (Real.exp t))) (Y n t)))‖ ≤
      K/(Real.exp t)^2*‖Ring.inverse (T n t) (Ring.inverse (spectralRemoteInitialFrame
        (spectralRemoteEndpointCoefficient (omega n) (eta n) (Real.exp t))) (Y n t))‖ := by
    rw [← hZ,spectralRemote_exp_inv_sq]
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D I) (Real.exp_pos _).le) (norm_nonneg _))
  exact spectralRemote_physical_robin (b n) (eta n) (omega n) (Real.exp t) K (T n t) (Y n t)
    hEt hbn.1 hbn.2 hK hcp hcm (hun t ht).2.1 hEs hTb hi'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatchedRobin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual matched weighted-Sobolev eigenpairs satisfy the uniform remote
Liouville Robin estimate. Every outgoing and coefficient-symbol input is
derived from the profile and eigenpair equations. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralRemote_matched_robin
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (eta : ℕ → ℝ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (homega : ∀ᶠ i in atTop, |(lam i).im| *Real.exp (-2*L i) ≤ 1/64)
    (heta : ∀ᶠ i in atTop, |eta i| *Real.exp (-4*L i) ≤ 1/256)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (eta i : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop, ∀ t ∈ Ioi (L i),
      let q := spectralRemoteLiouvilleState (Real.exp t) (spectralRemoteEigenpairState (f i) (g i) t)
      ‖spectralPhysicalDerivativeMap q-homogeneousDiagonal
        (Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1
          (radialShootingB (profileMatchingParameter (z i))) (eta i) (lam i).im (Real.exp t)) : ℂ))
        (-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1)
          (radialShootingB (profileMatchingParameter (z i))) (eta i) (lam i).im (Real.exp t)) : ℂ))
        (spectralPhysicalValueMap q)‖ ≤ A/Real.exp t*‖spectralPhysicalValueMap q‖ := by
  let b := fun i => radialShootingB (profileMatchingParameter (z i))
  let c := spectralRemoteLeadingCoefficient (fun i => (lam i).im) eta
  let B := fun i t => spectralRemotePhysicalBounded (radialShootingA (s i)) (b i) (lam i).re
    (spectralDiagonalCoefficient (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i) (Real.exp t)))
    (spectralCrossCoefficient (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i) (Real.exp t)))
  let Y := fun i => spectralRemoteEigenpairState (f i) (g i)
  have hc : HasUniformLogJetBound L 0 c := spectralRemote_leading_coefficient_symbol homega heta
  have hB : HasUniformLogJetBound L 0 B :=
    spectralRemote_matched_uniform_bounded s hs z z0 hz L hL (fun i => (lam i).re) hhalf hupper
  have hci : ∀ᶠ i in atTop, HasLogJetBound 0 (c i) :=
    Eventually.of_forall (fun i => spectralRemote_leading_individual _ _ i)
  have hBi : ∀ᶠ i in atTop, HasLogJetBound 0 (B i) :=
    Eventually.of_forall (fun i => spectralRemote_matched_bounded_symbol (s i) (z i) (hX i) (lam i).re)
  have hYi : ∀ᶠ i in atTop, HasLogJetBound 1 (Y i) :=
    Eventually.of_forall (fun i => spectralRemote_matched_state_symbol (s i) (z i) (hX i) (hmatch i)
      (eta i) N hN (lam i) (hhalf i) (f i) (g i) (hf i) (hg i) (he i)
      (hbounded i) (hL2f i) (hL2g i))
  have hb : ∀ᶠ i in atTop, 0 ≤ b i ∧ b i ≤ 1 := by
    apply Eventually.of_forall
    intro i
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    constructor <;> dsimp only [b] <;> linarith [hb.1,hb.2]
  have hode : ∀ᶠ i in atTop, ∀ t ∈ Ioi (L i),
      HasDerivAt (Y i) (((Real.exp t : ℂ)^2 • spectralRemotePhysicalLeading (c i t)+B i t) (Y i t)) t := by
    apply Eventually.of_forall
    intro i t ht
    have hcEq : spectralRemoteLeadingCoefficient (fun _ => (lam i).im) (fun _ => eta i) 0 t = c i t := by
      funext j
      rfl
    have hd := spectralRemoteEigenpairState_operator (radialShootingA (s i)) (b i) (eta i)
      (s i+radialInnerShootingThreshold) (radialMatchedProfile (s i) (z i))
      (f i) (g i) (lam i) (hf i) (hg i) (he i) t
    rw [hcEq] at hd
    exact hd

  exact spectralRemote_uniform_robin hL 1 b eta (fun i => (lam i).im) c B Y hc hB hci hBi hYi
    (spectralRemote_leading_coefficient_small homega heta)
    (fun i t => spectralRemote_leading_endpoint _ _ i t) hb hode

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteNaturalRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The natural remote radius satisfies the small normalized coefficient
bounds required for the uniform Robin estimate. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_natural_radius_bounds (ell : ℕ) (omega E : ℝ)
    (hE : 0 < E) (hscale : E^2 = 256*max ((ell : ℝ)+1) |omega|) :
    |omega| *Real.exp (-2*Real.log (E/2)) ≤ 1/64 ∧
    |(ell : ℝ)*(ell+10)| *Real.exp (-4*Real.log (E/2)) ≤ 1/256 := by
  have hp : 0 < E/2 := by positivity
  have he (n : ℕ) : Real.exp (-(n : ℝ)*Real.log (E/2)) = ((E/2)^n)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]
  have hmax := le_max_right ((ell : ℝ)+1) |omega|
  have hl := le_max_left ((ell : ℝ)+1) |omega|
  have hel : 0 ≤ (ell : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ max ((ell : ℝ)+1) |omega| := le_trans (by positivity) hl
  have heta : (ell : ℝ)*(ell+10) ≤ 4*((ell : ℝ)+1)^2 := by nlinarith [sq_nonneg ((ell : ℝ)-1)]
  have hsq : ((ell : ℝ)+1)^2 ≤ (max ((ell : ℝ)+1) |omega|)^2 := by nlinarith
  have he2 := he 2
  have he4 := he 4
  norm_num only [Nat.cast_ofNat] at he2 he4
  constructor
  · rw [he2]
    change |omega|/(E/2)^2 ≤ 1/64
    apply (div_le_iff₀ (pow_pos hp 2)).mpr
    nlinarith
  · rw [he4, abs_of_nonneg (by positivity : 0 ≤ (ell : ℝ)*(ell+10))]
    change (ell : ℝ)*(ell+10)/(E/2)^4 ≤ 1/256
    apply (div_le_iff₀ (pow_pos hp 4)).mpr
    have hfour : E^4 = 256^2*(max ((ell : ℝ)+1) |omega|)^2 := by
      rw [show E^4 = (E^2)^2 by ring, hscale]
      ring
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatchedEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! At the natural remote radius the actual matched eigenpair has the
outgoing boundary error needed by the coupled Green argument. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralRemote_matched_endpoint
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (E : ℕ → ℝ) (hE : Tendsto E atTop atTop)
    (hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im|)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop,
      let q := spectralPhysicalLiouvillePair (f i) (g i) (E i)
      let b := radialShootingB (profileMatchingParameter (z i))
      let eta := (ell i : ℝ)*(ell i+10)
      max ‖q.1.2-Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1 b eta (lam i).im (E i)) : ℂ)*q.1.1‖
        ‖q.2.2-(-Complex.I)*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1) b eta (lam i).im (E i)) : ℂ)*q.2.1‖ ≤
        A/E i*max ‖q.1.1‖ ‖q.2.1‖ := by
  let L := fun i => Real.log (E i/2)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (hE.atTop_div_const (by norm_num))
  have hEp : ∀ᶠ i in atTop, 0 < E i := hE.eventually (eventually_gt_atTop 0)
  have hsmall := hEp.and hscale
  have hb : ∀ᶠ i in atTop,
      |(lam i).im| *Real.exp (-2*L i) ≤ 1/64 ∧
      |(ell i : ℝ)*(ell i+10)| *Real.exp (-4*L i) ≤ 1/256 := by
    filter_upwards [hsmall] with i hi
    exact spectralRemote_natural_radius_bounds (ell i) (lam i).im (E i) hi.1 hi.2
  obtain ⟨A,hA,hbound⟩ := spectralRemote_matched_robin s hs z z0 hz hX hmatch N hN lam
    (fun i => (ell i : ℝ)*(ell i+10)) hhalf hupper L hL
    (hb.mono (fun _ hi => hi.1)) (hb.mono (fun _ hi => hi.2))
    f g hf hg he hbounded hL2f hL2g
  refine ⟨A,hA,?_⟩
  filter_upwards [hEp,hbound] with i hi hbi
  have ht : Real.log (E i) ∈ Ioi (L i) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hr := hbi (Real.log (E i)) ht
  rw [← spectralPhysicalLiouvillePair_remote, Real.exp_log hi] at hr
  dsimp only at hr
  rw [homogeneousDiagonal_apply] at hr
  exact hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedShellAbsorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Absorption for the matched weighted-Sobolev eigenpair, using its
remote Robin condition and coupled forcing bounds. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_shell_absorption
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (E : ℕ → ℝ) (hE : Tendsto E atTop atTop)
    (hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im|)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0))
    (C R : ℝ) (hC : 0 < C) (hR : innerBoundaryRadius < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ K J kap : ℝ,
      0 ≤ K → 0 ≤ J → 0 < kap → (K+1)*(B/E i+C/R)/kap^2 ≤ 1/2 →
      ∀ Sp Sm : SpectralScalarBoundarySystem R (E i) K,
      Sp.V = (fun r => (homogeneousSpectralLocalizationFrequency 1
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im r : ℂ)+
          Complex.I*((radialShootingA (s i)+(lam i).re-3 : ℝ) : ℂ)) →
      Sm.V = (fun r => (homogeneousSpectralLocalizationFrequency (-1)
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im r : ℂ)+
          Complex.I*((-(radialShootingA (s i)+(lam i).re-3) : ℝ) : ℂ)) →
      Sp.beta = Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im (E i)) : ℂ) →
      Sm.beta = -Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1)
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im (E i)) : ℂ) →
      (∀ r ∈ Icc R (E i), kap ≤ Sp.k r) → (∀ r ∈ Icc R (E i), kap ≤ Sm.k r) →
      (∀ w : ℂ, ∀ r ∈ Icc R (E i), spectralShellNorm (Sp.k r) (Sp.extension w r) ≤ J*Sp.k R*‖w‖) →
      (∀ w : ℂ, ∀ r ∈ Icc R (E i), spectralShellNorm (Sm.k r) (Sm.extension w r) ≤ J*Sm.k R*‖w‖) →
      let q := spectralPhysicalLiouvillePair (f i) (g i)
      let L := J*max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖)
      ∀ r ∈ Icc R (E i),
        spectralShellPairNorm (Sp.k r) (Sm.k r) (q r) ≤ 2*L ∧
        spectralShellPairNorm (Sp.k r) (Sm.k r)
          (q r-(Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r)) ≤
            2*((K+1)*(B/E i+C/R)/kap^2)*L := by
  obtain ⟨B,hB,hremote⟩ := spectralRemote_matched_endpoint s hs z z0 hz hX hmatch N hN lam ell
    hhalf hupper E hE hscale f g hf hg he hbounded hL2f hL2g
  refine ⟨B,hB,?_⟩
  filter_upwards [hremote,hs.tendsto_atTop.eventually (radialMatched_shell_boundary_absorb C hC),
    hE.eventually (eventually_ge_atTop R)] with i hrem habs hRE
  intro K J kap hK hJ hkap hsmall Sp Sm hVp hVm hbp hbm hkp hkm hextp hextm
  let q := spectralPhysicalLiouvillePair (f i) (g i)
  let L := J*max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖)
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hqc : ContinuousOn q (Icc R (E i)) :=
    (spectralPhysicalLiouvillePair_continuousOn (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10))
      (s i+radialInnerShootingThreshold) (radialMatchedProfile (s i) (z i)) (lam i)
      (f i) (g i) (hf i) (hg i) (he i)).mono (fun r hr => hR0.trans_le hr.1)
  apply habs (z i) (hX i) (hmatch i) R (E i) K kap B L hR hRE hkap hK hB hsmall
    Sp Sm hkp hkm q hqc
  · intro r hr
    rw [hVp]
    exact (spectralPhysicalLiouvillePair_equation (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10))
      (s i+radialInnerShootingThreshold) (radialMatchedProfile (s i) (z i)) (lam i)
      (f i) (g i) (hf i) (hg i) (he i) r (hR0.trans_le hr.1)).1
  · intro r hr
    rw [hVm]
    exact (spectralPhysicalLiouvillePair_equation (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10))
      (s i+radialInnerShootingThreshold) (radialMatchedProfile (s i) (z i)) (lam i)
      (f i) (g i) (hf i) (hg i) (he i) r (hR0.trans_le hr.1)).2
  · rw [hbp,hbm]
    exact hrem
  · intro r hr
    apply max_le
    · exact (hextp (q R).1.1 r hr).trans (by
        dsimp only [L]
        calc
          _ = J*(Sp.k R*‖(q R).1.1‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hJ)
    · exact (hextm (q R).2.1 r hr).trans (by
        dsimp only [L]
        calc
          _ = J*(Sm.k R*‖(q R).2.1‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hJ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedShellLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing Green correction for actual eigenpairs along escaping
parameter sequences. The comparison solutions may be selected afterward. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_shell_vanishing
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (E : ℕ → ℝ) (hE : Tendsto E atTop atTop)
    (hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im|)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0))
    (C R : ℝ) (hC : 0 < C) (hR : innerBoundaryRadius < R)
    (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) (kap : ℕ → ℝ)
    (hkap : Tendsto kap atTop atTop) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ Sp Sm : SpectralScalarBoundarySystem R (E i) K,
      Sp.V = (fun r => (homogeneousSpectralLocalizationFrequency 1
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im r : ℂ)+
          Complex.I*((radialShootingA (s i)+(lam i).re-3 : ℝ) : ℂ)) →
      Sm.V = (fun r => (homogeneousSpectralLocalizationFrequency (-1)
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im r : ℂ)+
          Complex.I*((-(radialShootingA (s i)+(lam i).re-3) : ℝ) : ℂ)) →
      Sp.beta = Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency 1
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im (E i)) : ℂ) →
      Sm.beta = -Complex.I*(Real.sqrt (homogeneousSpectralLocalizationFrequency (-1)
        (radialShootingB (profileMatchingParameter (z i))) ((ell i : ℝ)*(ell i+10)) (lam i).im (E i)) : ℂ) →
      (∀ r ∈ Icc R (E i), kap i ≤ Sp.k r) → (∀ r ∈ Icc R (E i), kap i ≤ Sm.k r) →
      (∀ w : ℂ, ∀ r ∈ Icc R (E i), spectralShellNorm (Sp.k r) (Sp.extension w r) ≤ J*Sp.k R*‖w‖) →
      (∀ w : ℂ, ∀ r ∈ Icc R (E i), spectralShellNorm (Sm.k r) (Sm.extension w r) ≤ J*Sm.k R*‖w‖) →
      let q := spectralPhysicalLiouvillePair (f i) (g i)
      let L := J*max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖)
      ∀ r ∈ Icc R (E i),
        spectralShellPairNorm (Sp.k r) (Sm.k r) (q r) ≤ 2*L ∧
        spectralShellPairNorm (Sp.k r) (Sm.k r)
          (q r-(Sp.extension (q R).1.1 r,Sm.extension (q R).2.1 r)) ≤
            eps*max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖) := by
  obtain ⟨B,hB,habs⟩ := spectralMatched_shell_absorption s hs z z0 hz hX hmatch N hN lam ell
    hhalf hupper E hE hscale f g hf hg he hbounded hL2f hL2g C R hC hR
  let delta := fun i => (K+1)*(B/E i+C/R)/(kap i)^2
  have hd : Tendsto delta atTop (𝓝 0) := spectralBoundaryError_tendsto E kap hE hkap K B C R
  have hdJ : Tendsto (fun i => (2*J)*delta i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (2*J)
  intro eps heps
  filter_upwards [habs,hkap.eventually (eventually_gt_atTop 0),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hdJ.eventually (gt_mem_nhds heps),hE.eventually (eventually_ge_atTop R)]
    with i hi hki hsmall hepsi hRE
  intro Sp Sm hVp hVm hbp hbm hkp hkm hextp hextm
  have hi' := hi K J (kap i) hK hJ hki hsmall.le Sp Sm hVp hVm hbp hbm hkp hkm hextp hextm
  dsimp only
  intro r hr
  have ht := hi' r hr
  refine ⟨ht.1,ht.2.trans ?_⟩
  let q := spectralPhysicalLiouvillePair (f i) (g i)
  have hv : 0 ≤ max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖) :=
    (mul_nonneg (Sp.positive_k R ⟨le_rfl,hRE⟩).le (norm_nonneg _)).trans (le_max_left _ _)
  calc
    _ = ((2*J)*delta i)*max (Sp.k R*‖(q R).1.1‖) (Sm.k R*‖(q R).2.1‖) := by
      dsimp only [delta,q]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hepsi.le hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseI
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular-dominated escaping case is impossible for matched
regular weighted-Sobolev eigenpairs with the constructed comparison and
outgoing data. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseI_exclusion
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hpos : ∀ i, 0 ≤ (lam i).im)
    (hescape : Tendsto (fun i => ((ell i : ℝ)*(ell i+10))/(1+(lam i).im)) atTop atTop)
    (E : ℕ → ℝ) (hE : Tendsto E atTop atTop)
    (hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im|)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hn : ∀ i, ∃ r : ℝ, 0 < r ∧ (f i r ≠ 0 ∨ g i r ≠ 0))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) : False := by
  let b := fun i => radialShootingB (profileMatchingParameter (z i))
  let gamma := fun i => radialShootingA (s i)+(lam i).re-3
  let R := innerBoundaryRadius+1
  have hR : innerBoundaryRadius < R := by dsimp only [R] <;> linarith
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  have hdata : ∀ᶠ i in atTop, 0 ≤ b i ∧ b i ≤ 1 ∧ 0 ≤ (lam i).im ∧
      |gamma i| ≤ 8 ∧ 0 < E i ∧ (E i)^2 = 256*max ((ell i : ℝ)+1) (lam i).im := by
    filter_upwards [hscale,hE.eventually (eventually_gt_atTop 0)] with i hi hiE
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    refine ⟨by dsimp only [b] <;> linarith [hb.1],by dsimp only [b] <;> linarith [hb.2],hpos i,?_,hiE,?_⟩
    · dsimp only [gamma]
      exact abs_le.mpr ⟨by linarith [hhalf i],by linarith [hupper i]⟩
    · simpa only [abs_of_nonneg (hpos i)] using hi
  obtain ⟨φ,K,J,kap,hφ,hK,hJ,hkap,hcomp⟩ := spectralCaseI_comparisons ell b
    (fun i => (lam i).im) gamma E R hR0 hescape hdata
  have herr := spectralMatched_shell_vanishing (s ∘ φ) (hs.comp hφ) (z ∘ φ) z0
    (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i)) N hN
    (lam ∘ φ) (ell ∘ φ) (fun i => hhalf (φ i)) (fun i => hupper (φ i)) (E ∘ φ)
    (hE.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hscale) (f ∘ φ) (g ∘ φ)
    (fun i => hf (φ i)) (fun i => hg (φ i)) (fun i => he (φ i))
    (fun i => hbounded (φ i)) (fun i => hL2f (φ i)) (fun i => hL2g (φ i))
    1 R (by norm_num) hR K J hK hJ kap hkap (1/96) (by norm_num)
  obtain ⟨i,hci,herri,hRE⟩ := (hcomp.and (herr.and
    ((hE.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R)))).exists
  obtain ⟨hF,Sp,Sm,hVp,hVm,hbp,hbm,hkp,hkm,hextp,hextm,hsp,hsm⟩ := hci
  have hi := herri Sp Sm hVp
    (by simpa only [Complex.ofReal_neg,gamma,b,Function.comp_def] using hVm)
    hbp hbm hkp hkm hextp hextm
  dsimp only at hi
  exact spectralForbidden_boundary_exclusion (radialShootingA (s (φ i))) (b (φ i))
    ((ell (φ i) : ℝ)*(ell (φ i)+10)) (s (φ i)+radialInnerShootingThreshold)
    (radialShootingInner_power_pos (s (φ i)) (profileMatchingParameter (z (φ i))))
    (radialMatchedProfile (s (φ i)) (z (φ i))) (f (φ i)) (g (φ i)) (lam (φ i))
    (radialMatchedProfile_differentiable (s (φ i)) (z (φ i)) (hX (φ i))
      (hmatch (φ i))).continuous.continuousOn (hf (φ i)) (hg (φ i)) (he (φ i)) (hn (φ i))
    R (E (φ i)) K hR0 hRE hF Sp Sm (1/24) (1/96) (by norm_num) (by norm_num)
    (by norm_num) hsp hsm (hi R ⟨le_rfl,hRE⟩).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNaturalRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the natural remote radius; its escape follows from the
angular-dominated hypothesis rather than an additional radius assumption. -/

open Filter
namespace DefocusingNLS

theorem spectralNaturalRadius_data (ell : ℕ) (omega : ℝ) :
    0 < spectralNaturalRadius ell omega ∧
    (spectralNaturalRadius ell omega)^2 = 256*max ((ell : ℝ)+1) omega := by
  have hs : 0 < max ((ell : ℝ)+1) omega :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨by dsimp only [spectralNaturalRadius] <;> positivity,?_⟩
  dsimp only [spectralNaturalRadius]
  rw [mul_pow,Real.sq_sqrt hs.le]
  norm_num

theorem spectralNaturalRadius_caseI_tendsto (ell : ℕ → ℕ) (b omega : ℕ → ℝ)
    (hdata : ∀ n, 0 ≤ b n ∧ b n ≤ 1 ∧ 0 ≤ omega n)
    (hescape : Tendsto (fun n => ((ell n : ℝ)*(ell n+10))/(1+omega n)) atTop atTop) :
    Tendsto (fun n => spectralNaturalRadius (ell n) (omega n)) atTop atTop := by
  let r := fun n => spectralTurningRoot 1 (b n) ((ell n : ℝ)*(ell n+10)) (omega n)
  have hr : ∀ n, 0 < r n ∧ homogeneousSpectralLocalizationFrequency 1 (b n)
      ((ell n : ℝ)*(ell n+10)) (omega n) (r n) = 0 := fun n =>
    spectralTurningRoot_data 1 _ _ _ (by positivity)
  have hrTop := spectralTurning_radius_escape_caseI 1 (by norm_num) b
    (fun n => (ell n : ℝ)*(ell n+10)) omega r hescape (Eventually.of_forall (fun n =>
      ⟨(hdata n).2.1,by positivity,(hdata n).2.2,(hr n).1,(hr n).2⟩))
  apply tendsto_atTop_mono _ hrTop
  intro n
  have hn := spectralNaturalRadius_data (ell n) (omega n)
  have hremote := spectralTurningRoot_remote (ell n) 1 (b n) (omega n)
    (spectralNaturalRadius (ell n) (omega n)) (by norm_num) (hdata n).1 (hdata n).2.2 hn.1 hn.2
  change r n ≤ _
  change 2*r n ≤ _ at hremote
  linarith [(hr n).1]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIConstructed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Angular-dominated escape is excluded without any assumed remote
radius or comparison-system data. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseI_oai
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i) = 0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hpos : ∀ i, 0 ≤ (lam i).im)
    (hescape : Tendsto (fun i => ((ell i : ℝ)*(ell i+10))/(1+(lam i).im)) atTop atTop)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (hn : ∀ i, ∃ r : ℝ, 0 < r ∧ (f i r ≠ 0 ∨ g i r ≠ 0))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f i r,g i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (f i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (g i) r‖^2) (Ioi 0)) : False := by
  let E := fun i => spectralNaturalRadius (ell i) (lam i).im
  have hdata : ∀ i, 0 ≤ radialShootingB (profileMatchingParameter (z i)) ∧
      radialShootingB (profileMatchingParameter (z i)) ≤ 1 ∧ 0 ≤ (lam i).im := by
    intro i
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    exact ⟨by linarith [hb.1],by linarith [hb.2],hpos i⟩
  have hE := spectralNaturalRadius_caseI_tendsto ell
    (fun i => radialShootingB (profileMatchingParameter (z i))) (fun i => (lam i).im) hdata hescape
  have hscale : ∀ᶠ i in atTop, (E i)^2 = 256*max ((ell i : ℝ)+1) |(lam i).im| :=
    Eventually.of_forall (fun i => by
      rw [abs_of_nonneg (hpos i)]
      exact (spectralNaturalRadius_data (ell i) (lam i).im).2)
  exact spectralMatched_caseI_exclusion s hs z z0 hz hX hmatch N hN lam ell hhalf hupper
    hpos hescape E hE hscale f g hf hg he hn hbounded hL2f hL2g

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralMatched_caseI_oai := @OAI.DefocusingNLS.spectralMatched_caseI_oai
