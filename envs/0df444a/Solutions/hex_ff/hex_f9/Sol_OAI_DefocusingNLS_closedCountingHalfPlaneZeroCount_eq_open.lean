-- Prove2me | solution 1 for OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:36:39.819386+00:00
-- url     : https://prove2.me/submissions/570bbcae-e693-4f16-98af-b033985bc4eb

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005
import Theorems.hex_12.hex_bb.Thm_OAI_DefocusingNLS_BoundaryCertificate_certificate_first

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificatePositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace DefocusingNLS.BoundaryCertificate

theorem row_zero_second_positive : positiveFirst16 (transformed 0 1 10 1) = true := by decide +kernel
theorem row_zero_third_positive : positiveFirst16 (transformed 0 10 1 0) = true := by decide +kernel

theorem row_one_second_positive : positiveFirst16 (transformed 1 1 10 1) = true := by decide +kernel
theorem row_one_third_positive : positiveFirst16 (transformed 1 10 1 0) = true := by decide +kernel

theorem row_two_second_positive : positiveFirst16 (transformed 2 1 10 1) = true := by decide +kernel
theorem row_two_third_positive : positiveFirst16 (transformed 2 10 1 0) = true := by decide +kernel

theorem row_three_second_positive : positiveFirst16 (transformed 3 1 10 1) = true := by decide +kernel
theorem row_three_third_positive : positiveFirst16 (transformed 3 10 1 0) = true := by decide +kernel

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowUniformGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.slowLaguerreB_zero _root_.OAI.DefocusingNLS.slowLaguerreC_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform spatial growth on compact parameter sets -/

open MeasureTheory

namespace DefocusingNLS

theorem norm_cpow_uniform_lower_bound (x q : ℂ) (δ A : ℝ)
    (hδ : 0 < δ) (hx : δ ≤ ‖x‖) (hA : 0 ≤ A) (hq : ‖q‖ ≤ A) :
    ‖x ^ (-q)‖ ≤ Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A := by
  have hxpos : 0 < ‖x‖ := hδ.trans_le hx
  have hqa : -A ≤ q.re ∧ q.re ≤ A := by
    have h := (Complex.abs_re_le_norm q).trans hq
    exact abs_le.mp h
  have hp : ‖x‖ ^ (-q.re) ≤ (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A := by
    rcases le_total 1 ‖x‖ with hn | hn
    · have h₁ := Real.rpow_le_rpow_of_exponent_le hn (show -q.re ≤ A by linarith)
      have h₂ := Real.rpow_le_rpow (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) hA
      exact (h₁.trans h₂).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg hδ.le _)))
    · have h₁ := Real.rpow_le_rpow_of_exponent_ge hxpos hn (show -A ≤ -q.re by linarith)
      have h₂ := Real.rpow_le_rpow_of_nonpos hδ hx (neg_nonpos.mpr hA)
      have h₃ : 1 ≤ (1 + ‖x‖) ^ A := Real.one_le_rpow (by linarith [norm_nonneg x]) hA
      calc
        _ ≤ δ ^ (-A) := h₁.trans h₂
        _ ≤ 1 + δ ^ (-A) := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  have hi : -(x.arg * (-q).im) ≤ Real.pi * A := by
    calc
      _ ≤ |x.arg * (-q).im| := neg_le_abs _
      _ = |x.arg| * |q.im| := by simp only [Complex.neg_im, abs_mul, abs_neg]
      _ ≤ Real.pi * A := mul_le_mul (Complex.abs_arg_le_pi x)
        ((Complex.abs_im_le_norm q).trans hq) (abs_nonneg _) Real.pi_pos.le
  calc
    _ ≤ ‖x‖ ^ (-q.re) * Real.exp (-(x.arg * (-q).im)) := by
      simpa only [Complex.neg_re, div_eq_mul_inv, ← Real.exp_neg] using Complex.norm_cpow_le x (-q)
    _ ≤ ((1 + δ ^ (-A)) * (1 + ‖x‖) ^ A) * Real.exp (Real.pi * A) :=
      mul_le_mul hp (Real.exp_le_exp.mpr hi) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem integrable_slowParameterMajorant (a b M : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hM : 0 ≤ M) :
    IntegrableOn (slowParameterMajorant a b M) (Set.Ioi 0) := by
  exact (((integrable_exp_neg_mul_rpow a ha).add
    (integrable_exp_neg_mul_rpow b (ha.trans_le hab))).add
      (integrable_exp_neg_mul_rpow (a + (M + 1)) (by linarith))).add
        (integrable_exp_neg_mul_rpow (b + (M + 1)) (by linarith))

theorem regularizedSlowKernel_uniform_spatial_bound (q : ℂ) (m : ℕ) (x : ℂ)
    (a b M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) (hqa : a ≤ q.re) (hqb : q.re ≤ b)
    (hqm : ‖(m : ℂ) - 1 - q‖ ≤ M) (hx : 0 ≤ x.re) (hxδ : δ ≤ ‖x‖)
    {u : ℝ} (hu : 0 < u) :
    ‖regularizedSlowKernel q m x u‖ ≤
      (M * Real.exp (Real.pi * M) / δ * (1 + δ⁻¹) ^ (M + 1)) *
        slowParameterMajorant a b M u := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le hxδ).ne'
  apply (regularizedSlowKernel_bounded_parameters q m x a b M hM hqa hqb hqm hx hx0 hu).trans
  change _ ≤ _ * (Real.exp (-u) * u ^ a + Real.exp (-u) * u ^ b +
    Real.exp (-u) * u ^ (a + (M + 1)) + Real.exp (-u) * u ^ (b + (M + 1)))
  gcongr

/-- Bounded parameters and a spatial distance from zero give one polynomial
bound valid on the whole closed right half-plane. -/
theorem exists_regularizedSlowSolution_uniform_bound (m : ℕ) (a b M δ A G : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q x : ℂ,
      a ≤ q.re → q.re ≤ b → ‖(m : ℂ) - 1 - q‖ ≤ M → ‖q‖ ≤ A →
      ‖(Complex.Gamma q)⁻¹‖ ≤ G → 0 ≤ x.re → δ ≤ ‖x‖ →
        ‖regularizedSlowSolution q m x‖ ≤ C * (1 + ‖x‖) ^ A := by
  let K := M * Real.exp (Real.pi * M) / δ * (1 + δ⁻¹) ^ (M + 1)
  let I := ‖∫ u : ℝ in Set.Ioi 0, slowParameterMajorant a b M u‖
  have hK : 0 ≤ K := by dsimp [K] <;> positivity
  have hI : 0 ≤ I := norm_nonneg _
  refine ⟨Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + G * (K * I)), by positivity, ?_⟩
  intro q x hqa hqb hqm hq hγ hx hxδ
  have hi : ‖∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u‖ ≤ K * I := by
    calc
      _ ≤ ∫ u : ℝ in Set.Ioi 0, K * slowParameterMajorant a b M u := by
        apply norm_integral_le_of_norm_le ((integrable_slowParameterMajorant a b M ha hab hM).const_mul K)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact regularizedSlowKernel_uniform_spatial_bound q m x a b M δ hM hδ hqa hqb hqm hx hxδ hu
      _ = K * ∫ u : ℝ in Set.Ioi 0, slowParameterMajorant a b M u := integral_const_mul _ _
      _ ≤ K * I := mul_le_mul_of_nonneg_left (by dsimp only [I]; rw [Real.norm_eq_abs]; exact le_abs_self _) hK
  have hb : ‖1 + (Complex.Gamma q)⁻¹ *
      ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u‖ ≤ 1 + G * (K * I) := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul]
    exact add_le_add le_rfl (mul_le_mul hγ hi (norm_nonneg _) hG)
  unfold regularizedSlowSolution
  rw [norm_mul]
  calc
    _ ≤ (Real.exp (Real.pi * A) * (1 + δ ^ (-A)) * (1 + ‖x‖) ^ A) *
        (1 + G * (K * I)) :=
      mul_le_mul (norm_cpow_uniform_lower_bound x q δ A hδ hxδ hA hq) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreParameterBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A common integrable bound for parameter-dependent Laguerre coefficients -/

open MeasureTheory Set Polynomial

namespace DefocusingNLS

theorem exists_slowLaguerre_parameter_majorant (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ z ∈ Metric.closedBall q (2 * ρ), -1 < z.re ∧
        ∀ t : ℝ, 0 < t →
          ‖laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t‖ ≤ bound t := by
  let ρ : ℝ := (q.re + 1) / 4
  let a : ℝ := q.re - 2 * ρ
  let b : ℝ := q.re + 2 * ρ
  let M : ℝ := ‖(m : ℂ) - 1 - q‖ + 2 * ρ
  let A : ℝ := ‖q‖ + 2 * ρ
  let δ : ℝ := |s.im|
  have hρ : 0 < ρ := by dsimp [ρ] <;> linarith
  have ha : -1 < a := by dsimp [a, ρ] <;> linarith
  have hab : a ≤ b := by dsimp [a, b] <;> linarith
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hδ : 0 < δ := abs_pos.mpr hsim
  have hparams (z : ℂ) (hz : z ∈ Metric.closedBall q (2 * ρ)) :
      a ≤ z.re ∧ z.re ≤ b ∧ ‖(m : ℂ) - 1 - z‖ ≤ M ∧ ‖z‖ ≤ A := by
    have hn : ‖z - q‖ ≤ 2 * ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hu := (Complex.re_le_norm (z - q)).trans hn
    have hl : (q - z).re ≤ 2 * ρ := by
      apply (Complex.re_le_norm (q - z)).trans
      simpa only [norm_sub_rev] using hn
    have hr : ‖(m : ℂ) - 1 - z‖ ≤ ‖(m : ℂ) - 1 - q‖ + ‖z - q‖ := by
      calc
        _ = ‖((m : ℂ) - 1 - q) - (z - q)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hnq : ‖z‖ ≤ ‖q‖ + ‖z - q‖ := by
      calc
        _ = ‖q + (z - q)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    simp only [Complex.sub_re] at hu hl
    exact ⟨by dsimp [a] <;> linarith, by dsimp [b] <;> linarith,
      by dsimp [M] <;> linarith, by dsimp [A] <;> linarith⟩
  have hγcont : Continuous (fun z : ℂ => (Complex.Gamma z)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨G, hG⟩ := (isCompact_closedBall q (2 * ρ)).exists_bound_of_continuousOn hγcont.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG q (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨C, hC, hb⟩ := exists_regularizedSlowSolution_uniform_bound m a b M δ A G
    ha hab hM hδ hA hG0
  obtain ⟨N, hN⟩ := exists_nat_gt A
  let P : ℂ[X] := (1 + X) ^ N * laguerrePolynomial n
  let D : ℝ := C * (1 + ‖s‖) ^ A
  refine ⟨ρ, hρ, fun t => D * ‖(Real.exp (-t) : ℂ) * P.eval (t : ℂ)‖,
    (integrableOn_exp_neg_polynomial P).norm.const_mul D, ?_⟩
  intro z hz
  obtain ⟨hza, hzb, hzm, hzA⟩ := hparams z hz
  refine ⟨ha.trans_le hza, ?_⟩
  intro t ht
  have hxδ : δ ≤ ‖(t : ℂ) - s‖ := by
    simpa only [δ, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((t : ℂ) - s)
  have hxre : 0 ≤ ((t : ℂ) - s).re := by simp [hsre, ht.le]
  have hxn : 1 + ‖(t : ℂ) - s‖ ≤ (1 + ‖s‖) * (1 + t) := by
    have h := norm_sub_le (t : ℂ) s
    rw [Complex.norm_of_nonneg ht.le] at h
    nlinarith [norm_nonneg s]
  have hbound : ‖regularizedSlowSolution z m ((t : ℂ) - s)‖ ≤ D * (1 + t) ^ N := by
    calc
      _ ≤ C * (1 + ‖(t : ℂ) - s‖) ^ A := hb z _ hza hzb hzm hzA (hG z hz) hxre hxδ
      _ ≤ C * ((1 + ‖s‖) * (1 + t)) ^ A := by gcongr
      _ = D * (1 + t) ^ A := by rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [D] <;> ring
      _ ≤ D * (1 + t) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [D] <;> positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN.le
  have hnorm : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
  simp only [laguerreIntegrand, shiftedSlowDerivative, iteratedDeriv_zero, laguerreValue,
    P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow, hnorm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-t) * ‖regularizedSlowSolution z m ((t : ℂ) - s)‖ *
        ‖(laguerrePolynomial n).eval (t : ℂ)‖ ≤
      Real.exp (-t) * (D * (1 + t) ^ N) * ‖(laguerrePolynomial n).eval (t : ℂ)‖ := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter holomorphy of the actual Laguerre coefficients -/

open MeasureTheory Filter Topology Set

namespace DefocusingNLS

theorem differentiableAt_laguerreIntegrand_parameter (q : ℂ) (m n : ℕ) (s : ℂ) (t : ℝ)
    (hq : -1 < q.re) (hsre : s.re = 0) (ht : 0 < t) :
    DifferentiableAt ℂ (fun z => laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t) q := by
  have hx : 0 < ((t : ℂ) - s).re := by simpa [hsre] using ht
  have h := differentiableAt_regularizedSlowSolution_parameter_closed q m ((t : ℂ) - s) hq hx.le
    (by intro hz; simp [hz] at hx)
  exact (h.const_mul (Real.exp (-t) : ℂ)).mul_const (laguerreValue n t)

theorem aestronglyMeasurable_slowLaguerreParameterDerivative (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AEStronglyMeasurable (slowLaguerreParameterDerivative q m n s) (volume.restrict (Ioi 0)) := by
  let ε : ℕ → ℂ := fun j => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)
  have hε : Tendsto ε atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall ?_⟩
    · simpa only [ε, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro j
      change ε j ≠ 0
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hmeas (j : ℕ) : AEStronglyMeasurable
      (fun t => (ε j)⁻¹ • (laguerreIntegrand (shiftedSlowDerivative 0 (q + ε j) m s) n t -
        laguerreIntegrand (shiftedSlowDerivative 0 q m s) n t)) (volume.restrict (Ioi 0)) := by
    have hqj : -1 < (q + ε j).re := by
      change -1 < q.re + 1 / ((j : ℝ) + 1)
      have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    convert! ((integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n (q + ε j) m s hqj hsre hsim).aestronglyMeasurable.sub
      (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n q m s hq hsre hsim).aestronglyMeasurable).const_smul ((ε j)⁻¹) using 1
    all_goals try with_reducible_and_instances rfl
  apply aestronglyMeasurable_of_tendsto_ae atTop hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (differentiableAt_laguerreIntegrand_parameter q m n s t hq hsre ht).hasDerivAt.tendsto_slope_zero.comp hε

theorem differentiableAt_slowLaguerreCoefficient (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowLaguerreCoefficient z m s n) q := by
  obtain ⟨ρ, hρ, bound, hbound, hb⟩ := exists_slowLaguerre_parameter_majorant q m n s hq hsre hsim
  have hinc (z : ℂ) (hz : z ∈ Metric.ball q ρ) :
      Metric.closedBall z ρ ⊆ Metric.closedBall q (2 * ρ) := by
    intro w hw
    have ht := dist_triangle w z q
    have h₁ := Metric.mem_closedBall.mp hw
    have h₂ := Metric.mem_ball.mp hz
    apply Metric.mem_closedBall.mpr
    linarith
  have hd (t : ℝ) (ht : 0 < t) (z : ℂ) (hz : z ∈ Metric.ball q ρ) :
      ‖slowLaguerreParameterDerivative z m n s t‖ ≤ bound t / ρ := by
    have hf : DifferentiableOn ℂ
        (fun w => laguerreIntegrand (shiftedSlowDerivative 0 w m s) n t)
        (Metric.closedBall q (2 * ρ)) := by
      intro w hw
      exact (differentiableAt_laguerreIntegrand_parameter w m n s t (hb w hw).1 hsre ht).differentiableWithinAt
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      (hf.diffContOnCl_ball (hinc z hz))
    intro w hw
    exact (hb w (hinc z hz (Metric.sphere_subset_closedBall hw))).2 t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t => laguerreIntegrand (shiftedSlowDerivative 0 z m s) n t)
    (F' := fun z t => slowLaguerreParameterDerivative z m n s t)
    (bound := fun t => bound t / ρ) (Metric.ball_mem_nhds q hρ)
    (by
      filter_upwards [Metric.ball_mem_nhds q hρ] with z hz
      exact (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n z m s
        (hb z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1 hsre hsim).aestronglyMeasurable)
    (integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 n q m s hq hsre hsim)
    (aestronglyMeasurable_slowLaguerreParameterDerivative q m n s hq hsre hsim)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact hd t ht z hz)
    (hbound.div_const ρ)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact (differentiableAt_laguerreIntegrand_parameter z m n s t
        (hb z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1 hsre ht).hasDerivAt)).2.differentiableAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedTailHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy of the normalized tail and its disk-valued ratio -/

open Set Polynomial

namespace DefocusingNLS

theorem differentiableAt_slowLaguerreB (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowLaguerreB z m s n) q := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hb := differentiableAt_regularizedSlowSolution_parameter_closed q m (-s) hq
    (by simp [hsre]) hs0
  have hsum : DifferentiableAt ℂ
      (fun z => ∑ j ∈ Finset.range n, slowLaguerreCoefficient z m s j) q :=
    DifferentiableAt.fun_sum fun j _ => differentiableAt_slowLaguerreCoefficient q m j s hq hsre hsim
  convert! hb.sub hsum using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  simp [slowLaguerreB, shiftedSlowDerivative]

theorem differentiableAt_normalizedSlowC (q : ℂ) (m n : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedSlowC z m s n) q := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  exact (differentiableAt_slowLaguerreB (q + 1) (m + 1) n s hq' hsre hsim).comp q
    (differentiableAt_id.add_const 1)

theorem differentiableAt_normalizedMatchingC (q : ℂ) (m K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => normalizedMatchingC z m s K) q := by
  have hp := ((ascPochhammer ℂ (K - 1)).hasDerivAt (q + 1)).differentiableAt.comp q
    (differentiableAt_id.add_const 1)
  exact (differentiableAt_normalizedSlowC q m K s hq hsre hsim).div hp
    (shiftedPochhammer_ne_zero q (K - 1) hq)

theorem analyticOnNhd_normalizedMatchingC (m K : ℕ) (s : ℂ)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticOnNhd ℂ (fun q => normalizedMatchingC q m s K) {q : ℂ | -1 < q.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro q hq
  exact (differentiableAt_normalizedMatchingC q m K s hq hsre hsim).differentiableWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingHomotopy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphic matching columns along the straight tail homotopy -/

open Matrix

namespace DefocusingNLS

/-- The scalar identifying the endpoint with the actual column is holomorphic
and nonzero throughout the counting half-plane, including q=0. -/
theorem analyticAt_matchingTailScalar (ℓ K : ℕ) (s q : ℂ)
    (hK : 3 ≤ K) (hq : -(1 / 32 : ℝ) ≤ q.re - (ℓ : ℝ) / 2)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticAt ℂ (fun z => (normalizedMatchingC z (ℓ + 6) s K)⁻¹) q ∧
      (normalizedMatchingC q (ℓ + 6) s K)⁻¹ ≠ 0 := by
  have hq' : -1 < q.re := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hC := (normalizedMatching_tail_disk (q.re - (ℓ : ℝ) / 2) ℓ K q s hq hK
    (by ring) hsre hsim).1
  exact ⟨((analyticOnNhd_normalizedMatchingC (ℓ + 6) K s hsre hsim) q hq').inv hC,
    inv_ne_zero hC⟩

theorem matchingColumnDeterminant_smul (a b : ℂ) (u v : Fin 2 → ℂ) :
    matchingColumnDeterminant (a • u) (b • v) = a * b * matchingColumnDeterminant u v := by
  simp only [matchingColumnDeterminant, Pi.smul_apply, smul_eq_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardConeTransport
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward transport of the homotopy cone -/

open Matrix Polynomial

namespace DefocusingNLS

/-- Avoiding the explicit forward/backward factors excludes a zero column,
without any assumption about the determinant of the two-channel problem. -/
theorem matchingHomotopyColumn_ne_zero_of_factors (M K : ℕ) (s q : ℂ) (ρ : ℝ)
    (h₁ : (ascPochhammer ℂ K).eval q ≠ 0)
    (h₂ : (ascPochhammer ℂ K).eval (q - M) ≠ 0) :
    matchingHomotopyColumn M K s ρ q ≠ 0 := by
  intro hz
  have h := forward_matchingHomotopyColumn M K s q ρ
  rw [hz, Matrix.mulVec_zero] at h
  have he := congrFun h 1
  change 0 = ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) * 1 at he
  rw [mul_one] at he
  exact (mul_ne_zero h₁ h₂) he.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

theorem matchingColumnDeterminant_eq_zero_imp_smul (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hdet : matchingColumnDeterminant u v = 0) :
    ∃ a : ℂ, v = a • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at hdet
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      ext i
      fin_cases i <;> simp [h₀, hz]
    have hv₀ : v 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hv₀, h₁]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [h₀]
    · change v 1 = (v 0 / u 0) * u 1
      field_simp [h₀]
      linear_combination hdet

/-- A positive sum of forward forms is incompatible with two dependent
nonzero columns having nonpositive individual forms. -/
theorem matchingColumnDeterminant_ne_zero_of_forward_forms (M : ℝ) (s₁ s₂ : ℂ)
    (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : matrixCone M s₁ T₁ u ≤ 0) (h₂ : matrixCone M s₂ T₂ v ≤ 0)
    (hpos : ∀ w : Fin 2 → ℂ, w ≠ 0 → 0 < matrixCone M s₁ T₁ w + matrixCone M s₂ T₂ w) :
    matchingColumnDeterminant u v ≠ 0 := by
  intro hdet
  obtain ⟨a, ha⟩ := matchingColumnDeterminant_eq_zero_imp_smul u v hu hdet
  have ha0 : a ≠ 0 := by intro hz; apply hv; simp [ha, hz]
  rw [ha, matrixCone_smul] at h₂
  have h₂' : matrixCone M s₂ T₂ u ≤ 0 := by
    by_contra hn
    have hp : 0 < Complex.normSq a * matrixCone M s₂ T₂ u :=
      mul_pos (Complex.normSq_pos.mpr ha0) (lt_of_not_ge hn)
    linarith
  exact (not_lt_of_ge (add_nonpos h₁ h₂')) (hpos u hu)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HermitianBoundaryForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positivity of the two-dimensional Hermitian boundary form -/

namespace DefocusingNLS

theorem hermitianPairForm_square (a d : ℝ) (c u v : ℂ) :
    a * hermitianPairForm a d c u v = Complex.normSq ((a : ℂ) * u + c * v) +
      (a * d - Complex.normSq c) * Complex.normSq v := by
  simp only [hermitianPairForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The elementary two-dimensional positive-definiteness criterion. -/
theorem hermitianPairForm_pos (a d : ℝ) (c u v : ℂ) (ha : 0 < a)
    (hdet : 0 < a * d - Complex.normSq c) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < hermitianPairForm a d c u v := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    simpa only [hermitianPairForm, hv, mul_zero, Complex.zero_re, Complex.normSq_zero,
      zero_mul, add_zero] using mul_pos ha (Complex.normSq_pos.mpr hu)
  · have hpos : 0 < a * hermitianPairForm a d c u v := by
      rw [hermitianPairForm_square]
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (mul_pos hdet (Complex.normSq_pos.mpr hv))
    exact pos_of_mul_pos_right hpos ha.le

/-- A positive determinant prevents the leading coefficient from crossing zero.
A single positive value therefore determines the sign on the whole line. -/
theorem positive_leading_coefficient_of_det (a d : ℝ → ℝ) (c : ℝ → ℂ)
    (ha : Continuous a) (hdet : ∀ t, 0 < a t * d t - Complex.normSq (c t))
    (t₀ : ℝ) (h₀ : 0 < a t₀) : ∀ t, 0 < a t := by
  intro t
  by_contra ht
  have ht' : a t ≤ 0 := le_of_not_gt ht
  obtain ⟨x, hx⟩ := intermediate_value_univ t t₀ ha ⟨ht', h₀.le⟩
  have h := hdet x
  rw [hx, zero_mul, zero_sub] at h
  linarith [Complex.normSq_nonneg (c x)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardHermitianForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Hermitian matrix represented by a finite forward cone -/

open Matrix

namespace DefocusingNLS

theorem hermitianPairForm_add (a₁ a₂ d₁ d₂ : ℝ) (c₁ c₂ u v : ℂ) :
    hermitianPairForm (a₁ + a₂) (d₁ + d₂) (c₁ + c₂) u v =
      hermitianPairForm a₁ d₁ c₁ u v + hermitianPairForm a₂ d₂ c₂ u v := by
  simp only [hermitianPairForm, add_mul, Complex.add_re]
  ring

/-- Positive leading entry and determinant of the summed Hermitian matrix
supply the positivity needed for exclusion of matching zeros. -/
theorem positive_sum_matrixCone (M : ℝ) (s₁ s₂ : ℂ)
    (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) (hs₁ : s₁.re = 0) (hs₂ : s₂.re = 0)
    (ha : 0 < (forwardFormEntry M s₁ T₁ 0 0).re + (forwardFormEntry M s₂ T₂ 0 0).re)
    (hdet : 0 <
      ((forwardFormEntry M s₁ T₁ 0 0).re + (forwardFormEntry M s₂ T₂ 0 0).re) *
      ((forwardFormEntry M s₁ T₁ 1 1).re + (forwardFormEntry M s₂ T₂ 1 1).re) -
      Complex.normSq (forwardFormEntry M s₁ T₁ 0 1 + forwardFormEntry M s₂ T₂ 0 1))
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone M s₁ T₁ w + matrixCone M s₂ T₂ w := by
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hw
    ext i
    fin_cases i <;> simp [hn.1, hn.2]
  have h := hermitianPairForm_pos _ _ _ (w 0) (w 1) ha hdet hw'
  rw [hermitianPairForm_add, forwardFormEntry_pairForm M s₁ T₁ hs₁,
    forwardFormEntry_pairForm M s₂ T₂ hs₂] at h
  have he : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  rw [he] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial structure of the finite forward matrix

Only the constant coefficient depends on the spectral shift. The leading
matrix is computed for every truncation depth, independently of parameters.
-/

open Polynomial Matrix

namespace DefocusingNLS

theorem boundaryLinear_degree (a : ℂ) : (boundaryLinear a).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le (Complex.I : ℂ) (X : Polynomial ℂ)).trans (by simp)

theorem boundaryForwardStep_degree (M : ℝ) (s a : ℂ) (i j : Fin 2) :
    (boundaryForwardStep M s a i j).natDegree ≤ 1 := by
  fin_cases i <;> fin_cases j
  · exact boundaryLinear_degree _
  · change (C s).natDegree ≤ 1
    simp
  · change (-boundaryLinear a).natDegree ≤ 1
    simpa only [natDegree_neg] using boundaryLinear_degree a
  · change (boundaryLinear a - C (M : ℂ) - C s).natDegree ≤ 1
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    exact (natDegree_sub_le _ _).trans (max_le (boundaryLinear_degree _) (by simp))

theorem boundaryForwardProduct_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (i j : Fin 2) : (boundaryForwardProduct M s a K i j).natDegree ≤ K := by
  induction K generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [boundaryForwardProduct]
  | succ K ih =>
    change (∑ k, boundaryForwardStep M s (a K) i k *
      boundaryForwardProduct M s a K k j).natDegree ≤ K + 1
    rw [Fin.sum_univ_two]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le.trans (add_le_add (boundaryForwardStep_degree ..) (ih ..))).trans
        (by omega)
    · exact (natDegree_mul_le.trans (add_le_add (boundaryForwardStep_degree ..) (ih ..))).trans
        (by omega)

theorem boundaryLinear_mul_top (a : ℂ) (p : Polynomial ℂ) (K : ℕ)
    (hp : p.natDegree ≤ K) :
    (boundaryLinear a * p).coeff (K + 1) = Complex.I * p.coeff K := by
  have hz : p.coeff (K + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [boundaryLinear, add_mul, mul_assoc, coeff_X_mul, hz]

theorem boundaryForwardProduct_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) :
    (boundaryForwardProduct M s a K 0 0).coeff K = Complex.I ^ K ∧
    (boundaryForwardProduct M s a K 0 1).coeff K = 0 ∧
    (boundaryForwardProduct M s a K 1 0).coeff K = -(K : ℂ) * Complex.I ^ K ∧
    (boundaryForwardProduct M s a K 1 1).coeff K = Complex.I ^ K := by
  induction K with
  | zero => simp [boundaryForwardProduct]
  | succ K ih =>
    have hz (i j : Fin 2) : (boundaryForwardProduct M s a K i j).coeff (K + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((boundaryForwardProduct_degree M s a K i j).trans_lt (by omega))
    have ht (i j : Fin 2) := boundaryLinear_mul_top (a K)
      (boundaryForwardProduct M s a K i j) K (boundaryForwardProduct_degree ..)
    simp only [boundaryForwardProduct, Matrix.mul_apply, Fin.sum_univ_two,
      boundaryForwardStep, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_mul, neg_mul, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, hz, mul_zero,
      add_zero, sub_zero, ht, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    push_cast
    simp only [pow_succ]
    constructor
    · ring
    constructor
    · trivial
    constructor <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHermitianPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Hermitian polynomial and its reflected boundary sum -/

open Polynomial Matrix

namespace DefocusingNLS

theorem coeff_sharpPolynomial (p : Polynomial ℂ) (n : ℕ) :
    (sharpPolynomial p).coeff n = star (p.coeff n) * (-1) ^ n := by
  rw [sharpPolynomial, comp_C_mul_X_coeff, coeff_conjugatePolynomial]

theorem sharpPolynomial_degree (p : Polynomial ℂ) :
    (sharpPolynomial p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sharpPolynomial, coeff_eq_zero_of_natDegree_lt hn, star_zero, zero_mul]

theorem hermitianPolynomial_degree (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).natDegree ≤ 2 * K := by
  have hp (a b c d : Fin 2) :
      (conjugatePolynomial (T a b) * T c d).natDegree ≤ 2 * K := by
    exact natDegree_mul_le.trans ((add_le_add
      ((conjugatePolynomial_degree _).trans (hT a b)) (hT c d)).trans (by omega))
  apply natDegree_add_le_of_degree_le
  · simpa only [mul_assoc] using
      (natDegree_C_mul_le (M : ℂ) (conjugatePolynomial (T 0 i) * T 0 j)).trans (hp ..)
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le_of_le (hp 0 i 1 j) (hp 1 i 0 j)).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem hermitianPolynomial_top (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).coeff (2 * K) =
      forwardFormEntry M s (fun a b => (T a b).coeff K) i j := by
  have hc (a b c d : Fin 2) :
      (conjugatePolynomial (T a b) * T c d).coeff (2 * K) =
        star ((T a b).coeff K) * (T c d).coeff K := by
    rw [show 2 * K = K + K by omega, coeff_mul_add_eq_of_natDegree_le
      ((conjugatePolynomial_degree _).trans (hT a b)) (hT c d), coeff_conjugatePolynomial]
  simp only [hermitianPolynomial, mul_assoc, coeff_add, coeff_C_mul, coeff_sub, hc,
    forwardFormEntry]

theorem reflectedHermitianPolynomial_degree (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (K : ℕ)
    (hT : ∀ i j, (T i j).natDegree ≤ K) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s T i j).natDegree ≤ 2 * K :=
  natDegree_add_le_of_degree_le (hermitianPolynomial_degree M s T K hT i j)
    ((sharpPolynomial_degree _).trans (hermitianPolynomial_degree M s T K hT i j))

theorem reflectedHermitianPolynomial_coefficient (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) (n : ℕ) :
    (reflectedHermitianPolynomial M s T i j).coeff n =
      (hermitianPolynomial M s T i j).coeff n +
        star ((hermitianPolynomial M s T i j).coeff n) * (-1) ^ n := by
  simp only [reflectedHermitianPolynomial, coeff_add, coeff_sharpPolynomial]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificateSemantics
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the boundary coefficient recipe -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem sharpPolynomial_cons (z : ℂ) (p : Polynomial ℂ) :
    sharpPolynomial (C z + X * p) = C (star z) - X * sharpPolynomial p := by
  simp only [sharpPolynomial, conjugatePolynomial, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, add_comp, mul_comp, C_comp, X_comp]
  simp only [map_neg, map_one, neg_one_mul, starRingEnd_apply]
  ring

theorem sharpAux_sound (b : Bool) {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (sharpAux b as) (if b then -sharpPolynomial p else sharpPolynomial p) := by
  induction as generalizing b p with
  | nil =>
    change p = 0 at hp
    subst p
    cases b <;> simp [sharpAux, EnclosesPolynomial, sharpPolynomial, conjugatePolynomial]
  | cons a as ih =>
    obtain ⟨z, q, hz, hq, rfl⟩ := hp
    cases b
    · refine ⟨star z, -sharpPolynomial q, conj_sound hz, ih true hq, ?_⟩
      change sharpPolynomial (C z + X * q) = C (star z) + X * (-sharpPolynomial q)
      rw [sharpPolynomial_cons]
      ring
    · refine ⟨-star z, sharpPolynomial q, neg_sound (conj_sound hz), ih false hq, ?_⟩
      change -sharpPolynomial (C z + X * q) = C (-star z) + X * sharpPolynomial q
      rw [sharpPolynomial_cons, map_neg]
      ring

theorem sharp_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) : EnclosesPolynomial (sharp as) (sharpPolynomial p) :=
  sharpAux_sound false hp

theorem symmetrize_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (symmetrize as) (p + sharpPolynomial p) :=
  addPolynomial_sound hp (sharp_sound hp)

theorem hermitian_sound (ell : ℕ) (s : ℂ)
    (hs : EnclosesPolynomial [coefficient 0 270506819 2] (C s))
    {x y z w : List GaussianEnclosure} {X Y Z W : Polynomial ℂ}
    (hx : EnclosesPolynomial x X) (hy : EnclosesPolynomial y Y)
    (hz : EnclosesPolynomial z Z) (hw : EnclosesPolynomial w W) :
    EnclosesPolynomial (hermitian ell x y z w)
      (C ((100000000 * (ell + 5) : ℤ) : ℂ) * conjugatePolynomial X * Z +
        C s * (conjugatePolynomial X * W - conjugatePolynomial Y * Z)) :=
  addPolynomial_sound
    (mulPolynomial_sound (mulPolynomial_sound (constant_sound _) (conjPolynomial_sound hx)) hz)
    (mulPolynomial_sound hs (subPolynomial_sound
      (mulPolynomial_sound (conjPolynomial_sound hx) hw)
      (mulPolynomial_sound (conjPolynomial_sound hy) hz)))

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureInputs
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter-box inputs to the exact boundary enclosure -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem inputS_sound (Z : ℝ) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial [coefficient 0 270506819 2] (inputS Z) := by
  refine ⟨Complex.I * (100000000 * Z : ℝ), 0, ?_, rfl, by simp [inputS]⟩
  change ‖Complex.I * (100000000 * Z : ℝ) -
    ((⟨0, 270506819⟩ : GaussianInt) : ℂ)‖ ≤ 2
  have he : Complex.I * (100000000 * Z : ℝ) -
      ((⟨0, 270506819⟩ : GaussianInt) : ℂ) =
      ((100000000 * Z - 270506819 : ℝ) : ℂ) * Complex.I := by
    rw [GaussianInt.toComplex_def']
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact hZ

theorem inputT_sound (ell n : ℕ) (b : ℝ) (hb : |100000000 * b - 33477607| ≤ 2) :
    EnclosesPolynomial
      [coefficient (inputReal ell n) (-33477607) 2, coefficient 0 100000000 0]
      (inputT ell n b) := by
  refine ⟨(inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ),
    C (Complex.I * (100000000 : ℝ)), ?_, ?_, rfl⟩
  · change ‖(inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ) -
      ((⟨inputReal ell n, -33477607⟩ : GaussianInt) : ℂ)‖ ≤ 2
    have he : (inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ) -
        ((⟨inputReal ell n, -33477607⟩ : GaussianInt) : ℂ) =
        ((100000000 * b - 33477607 : ℝ) : ℂ) * (-Complex.I) := by
      rw [GaussianInt.toComplex_def']
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one]
    exact hb
  · refine ⟨Complex.I * (100000000 : ℝ), 0, ?_, rfl, by simp⟩
    norm_num [Encloses, coefficient, GaussianInt.toComplex_def', mul_comm]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureState
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the complete uncertain forward recurrence -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem step_sound (ell n : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    {xy : State} {pq : PolynomialState} (h : EnclosesState xy pq) :
    EnclosesState (step ell n xy)
      (polynomialStep (C ((100000000 * (ell + 5) : ℤ) : ℂ)) (inputS Z) (inputT ell n b) pq) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := h
  have ht := inputT_sound ell n b hb
  have hs := inputS_sound Z hZ
  have hM := constant_sound (100000000 * (ell + 5))
  have hd := subPolynomial_sound ht hM
  have hx₀' := addPolynomial_sound (mulPolynomial_sound ht hx₀) (mulPolynomial_sound hs hy₀)
  have hx₁' := addPolynomial_sound (mulPolynomial_sound ht hx₁) (mulPolynomial_sound hs hy₁)
  exact ⟨hx₀', hx₁', subPolynomial_sound (mulPolynomial_sound hd hy₀) hx₀',
    subPolynomial_sound (mulPolynomial_sound hd hy₁) hx₁'⟩

/-- Every coefficient enclosure is valid for the same actual parameter pair. -/
theorem state_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (n : ℕ) : EnclosesState (state ell n) (polynomialState ell b Z n) := by
  induction n with
  | zero =>
    exact ⟨by simpa [state, polynomialState] using constant_sound 1,
      by simpa [state, polynomialState] using constant_sound 0,
      by simpa [state, polynomialState] using constant_sound 0,
      by simpa [state, polynomialState] using constant_sound 1⟩
  | succ n ih => exact step_sound ell n b Z hb hZ ih

attribute [local irreducible] state polynomialState

/-- The raw determinant enclosure bounds the coherent determinant before any
reality, parity or degree truncation is applied. -/
theorem determinant_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    let pq := polynomialState ell b Z 8
    let M := ((100000000 * (ell + 5) : ℤ) : ℂ)
    let s := Complex.I * (100000000 * Z : ℝ)
    let A := C M * conjugatePolynomial pq.1.1 * pq.1.1 +
      C s * (conjugatePolynomial pq.1.1 * pq.2.1 - conjugatePolynomial pq.2.1 * pq.1.1)
    let D := C M * conjugatePolynomial pq.1.2 * pq.1.2 +
      C s * (conjugatePolynomial pq.1.2 * pq.2.2 - conjugatePolynomial pq.2.2 * pq.1.2)
    let C' := C M * conjugatePolynomial pq.1.1 * pq.1.2 +
      C s * (conjugatePolynomial pq.1.1 * pq.2.2 - conjugatePolynomial pq.2.1 * pq.1.2)
    EnclosesPolynomial (determinant ell)
      ((A + sharpPolynomial A) * (D + sharpPolynomial D) -
        (C' + sharpPolynomial C') * conjugatePolynomial (C' + sharpPolynomial C')) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := state_sound ell b Z hb hZ 8
  have hs := inputS_sound Z hZ
  have hA := symmetrize_sound (hermitian_sound ell _ hs hx₀ hy₀ hx₀ hy₀)
  have hD := symmetrize_sound (hermitian_sound ell _ hs hx₁ hy₁ hx₁ hy₁)
  have hC := symmetrize_sound (hermitian_sound ell _ hs hx₀ hy₀ hx₁ hy₁)
  exact subPolynomial_sound (mulPolynomial_sound hA hD)
    (mulPolynomial_sound hC (conjPolynomial_sound hC))

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural cancellation in the boundary determinant

The proof holds for every coherent choice of constant terms. It never uses
cancellation observed at the certificate's central parameter values.
-/

open Polynomial Matrix

namespace DefocusingNLS

theorem boundaryForwardProduct_top_matrix (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) :
    (fun i j => (boundaryForwardProduct M s a K i j).coeff K) = boundaryLeadingMatrix K := by
  have h := boundaryForwardProduct_top M s a K
  ext i j
  fin_cases i <;> fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem star_I_pow_mul (K : ℕ) : star (Complex.I ^ K) * Complex.I ^ K = 1 := by
  rw [star_pow, ← mul_pow]
  simp

theorem forwardFormEntry_boundaryLeadingMatrix (M : ℝ) (s : ℂ) (K : ℕ) (i j : Fin 2) :
    forwardFormEntry M s (boundaryLeadingMatrix K) i j =
      (!![(M : ℂ), s; -s, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have h := star_I_pow_mul K
  have hK : star (K : ℂ) = (K : ℂ) := by simp
  fin_cases i <;> fin_cases j
  · change (M : ℂ) * star (Complex.I ^ K) * Complex.I ^ K +
      s * (star (Complex.I ^ K) * (-(K : ℂ) * Complex.I ^ K) -
        star (-(K : ℂ) * Complex.I ^ K) * Complex.I ^ K) = M
    simp only [star_mul, star_neg, hK]
    linear_combination (M : ℂ) * h
  · change (M : ℂ) * star (Complex.I ^ K) * 0 +
      s * (star (Complex.I ^ K) * Complex.I ^ K -
        star (-(K : ℂ) * Complex.I ^ K) * 0) = s
    simp only [mul_zero, sub_zero, zero_add]
    rw [h, mul_one]
  · change (M : ℂ) * star (0 : ℂ) * Complex.I ^ K +
      s * (star (0 : ℂ) * (-(K : ℂ) * Complex.I ^ K) -
        star (Complex.I ^ K) * Complex.I ^ K) = -s
    simp only [star_zero, mul_zero, zero_mul, zero_add, zero_sub, h, mul_neg_one]
  · change (M : ℂ) * star (0 : ℂ) * 0 +
      s * (star (0 : ℂ) * Complex.I ^ K - star (Complex.I ^ K) * 0) = 0
    simp

theorem boundaryHermitian_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ) (i j : Fin 2) :
    (hermitianPolynomial M s (boundaryForwardProduct M s a K) i j).coeff (2 * K) =
      (!![(M : ℂ), s; -s, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [hermitianPolynomial_top M s _ K (boundaryForwardProduct_degree M s a K),
    boundaryForwardProduct_top_matrix, forwardFormEntry_boundaryLeadingMatrix]

theorem boundaryReflected_top (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) i j).coeff (2 * K) =
      (!![((2 * M : ℝ) : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [reflectedHermitianPolynomial_coefficient, boundaryHermitian_top]
  have he : (-1 : ℂ) ^ (2 * K) = 1 := by rw [pow_mul]; simp
  have hM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
  fin_cases i <;> fin_cases j <;>
    simp [he, hM, star_eq_neg_of_re_zero s hs]
  ring

theorem conjugatePolynomial_add (p q : Polynomial ℂ) :
    conjugatePolynomial (p + q) = conjugatePolynomial p + conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_sub (p q : Polynomial ℂ) :
    conjugatePolynomial (p - q) = conjugatePolynomial p - conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_mul (p q : Polynomial ℂ) :
    conjugatePolynomial (p * q) = conjugatePolynomial p * conjugatePolynomial q := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_C (z : ℂ) : conjugatePolynomial (C z) = C (star z) := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_conjugate (p : Polynomial ℂ) :
    conjugatePolynomial (conjugatePolynomial p) = p := by
  ext n
  simp only [coeff_conjugatePolynomial, star_star]

theorem hermitianPolynomial_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i j : Fin 2) :
    conjugatePolynomial (hermitianPolynomial M s T j i) = hermitianPolynomial M s T i j := by
  have hM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
  simp only [hermitianPolynomial, conjugatePolynomial_add, conjugatePolynomial_mul,
    conjugatePolynomial_sub, conjugatePolynomial_C, conjugatePolynomial_conjugate,
    hM, star_eq_neg_of_re_zero s hs, map_neg]
  ring

theorem hermitianPolynomial_diagonal_coefficient (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i : Fin 2) (n : ℕ) :
    star ((hermitianPolynomial M s T i i).coeff n) =
      (hermitianPolynomial M s T i i).coeff n := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff n)
    (hermitianPolynomial_conjugate M s T hs i i)
  simpa only [coeff_conjugatePolynomial] using h

theorem reflectedHermitianPolynomial_diagonal_odd (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i : Fin 2) (n : ℕ)
    (hn : Odd n) : (reflectedHermitianPolynomial M s T i i).coeff n = 0 := by
  rw [reflectedHermitianPolynomial_coefficient,
    hermitianPolynomial_diagonal_coefficient M s T hs, hn.neg_one_pow]
  ring

theorem boundaryReflected_offDiagonal_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) 0 1).natDegree ≤ 2 * K - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = 2 * K
  · subst n
    exact boundaryReflected_top M s a K hs 0 1
  · exact coeff_eq_zero_of_natDegree_lt
      ((reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 0 1).trans_lt
        (by omega))

theorem boundaryReflected_secondDiagonal_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (reflectedHermitianPolynomial M s (boundaryForwardProduct M s a K) 1 1).natDegree ≤ 2 * K - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = 2 * K
  · subst n
    exact boundaryReflected_top M s a K hs 1 1
  by_cases ho : n = 2 * K - 1
  · apply reflectedHermitianPolynomial_diagonal_odd M s _ hs 1 n
    exact ⟨K - 1, by omega⟩
  · exact coeff_eq_zero_of_natDegree_lt
      ((reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 1 1).trans_lt
        (by omega))

/-- The cancellation required by the finite certificate is uniform throughout
its parameter box: at depth eight the determinant has degree at most thirty. -/
theorem boundaryDeterminantPolynomial_degree (M : ℝ) (s : ℂ) (a : ℕ → ℂ)
    (K : ℕ) (hK : 0 < K) (hs : s.re = 0) :
    (boundaryDeterminantPolynomial M s a K).natDegree ≤ 4 * K - 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans ((add_le_add
      (reflectedHermitianPolynomial_degree M s _ K (boundaryForwardProduct_degree M s a K) 0 0)
      (boundaryReflected_secondDiagonal_degree M s a K hK hs)).trans (by omega))
  · exact natDegree_mul_le.trans ((add_le_add
      (boundaryReflected_offDiagonal_degree M s a K hK hs)
      ((conjugatePolynomial_degree _).trans
        (boundaryReflected_offDiagonal_degree M s a K hK hs))).trans (by omega))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPolynomialParity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reality and evenness of the coherent boundary determinant -/

open Polynomial

namespace DefocusingNLS

theorem coeff_reflectPolynomial (p : Polynomial ℂ) (n : ℕ) :
    (reflectPolynomial p).coeff n = p.coeff n * (-1) ^ n := by
  rw [reflectPolynomial, comp_C_mul_X_coeff]

theorem reflectPolynomial_add (p q : Polynomial ℂ) :
    reflectPolynomial (p + q) = reflectPolynomial p + reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_sub (p q : Polynomial ℂ) :
    reflectPolynomial (p - q) = reflectPolynomial p - reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_mul (p q : Polynomial ℂ) :
    reflectPolynomial (p * q) = reflectPolynomial p * reflectPolynomial q := by
  simp [reflectPolynomial]

theorem reflectPolynomial_reflect (p : Polynomial ℂ) :
    reflectPolynomial (reflectPolynomial p) = p := by
  ext n
  rw [coeff_reflectPolynomial, coeff_reflectPolynomial, mul_assoc, ← mul_pow]
  simp

theorem reflectPolynomial_conjugate (p : Polynomial ℂ) :
    reflectPolynomial (conjugatePolynomial p) = conjugatePolynomial (reflectPolynomial p) := by
  ext n
  simp only [coeff_reflectPolynomial, coeff_conjugatePolynomial, star_mul, star_pow]
  simp [mul_comm]

theorem sharpPolynomial_eq_reflect (p : Polynomial ℂ) :
    sharpPolynomial p = reflectPolynomial (conjugatePolynomial p) := rfl

theorem reflectedHermitian_reflect_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    reflectPolynomial (reflectedHermitianPolynomial M s T i j) =
      conjugatePolynomial (reflectedHermitianPolynomial M s T i j) := by
  unfold reflectedHermitianPolynomial
  rw [reflectPolynomial_add, conjugatePolynomial_add, sharpPolynomial_eq_reflect,
    reflectPolynomial_reflect, ← reflectPolynomial_conjugate,
    conjugatePolynomial_conjugate]
  exact add_comm _ _

theorem reflectedHermitian_conjugate_transpose (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (i j : Fin 2) :
    conjugatePolynomial (reflectedHermitianPolynomial M s T j i) =
      reflectedHermitianPolynomial M s T i j := by
  unfold reflectedHermitianPolynomial
  rw [conjugatePolynomial_add, sharpPolynomial_eq_reflect, ← reflectPolynomial_conjugate,
    conjugatePolynomial_conjugate, hermitianPolynomial_conjugate M s T hs]
  rw [sharpPolynomial_eq_reflect, hermitianPolynomial_conjugate M s T hs]

theorem boundaryDeterminantPolynomial_real (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) :
    conjugatePolynomial (boundaryDeterminantPolynomial M s a K) =
      boundaryDeterminantPolynomial M s a K := by
  unfold boundaryDeterminantPolynomial
  simp only [conjugatePolynomial_sub, conjugatePolynomial_mul,
    conjugatePolynomial_conjugate,
    reflectedHermitian_conjugate_transpose M s _ hs 0 0,
    reflectedHermitian_conjugate_transpose M s _ hs 1 1]
  ring

theorem boundaryDeterminantPolynomial_even (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K : ℕ)
    (hs : s.re = 0) :
    reflectPolynomial (boundaryDeterminantPolynomial M s a K) =
      boundaryDeterminantPolynomial M s a K := by
  unfold boundaryDeterminantPolynomial
  simp only [reflectPolynomial_sub, reflectPolynomial_mul,
    reflectedHermitian_reflect_conjugate, reflectPolynomial_conjugate,
    reflectedHermitian_conjugate_transpose M s _ hs 0 0,
    reflectedHermitian_conjugate_transpose M s _ hs 1 1,
    conjugatePolynomial_conjugate]
  ring

theorem boundaryDeterminantPolynomial_coeff_im (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K n : ℕ)
    (hs : s.re = 0) : ((boundaryDeterminantPolynomial M s a K).coeff n).im = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => (p.coeff n).im)
    (boundaryDeterminantPolynomial_real M s a K hs)
  simp only [coeff_conjugatePolynomial, Complex.star_def, Complex.conj_im] at h
  linarith

theorem boundaryDeterminantPolynomial_coeff_odd (M : ℝ) (s : ℂ) (a : ℕ → ℂ) (K n : ℕ)
    (hs : s.re = 0) (hn : Odd n) : (boundaryDeterminantPolynomial M s a K).coeff n = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff n)
    (boundaryDeterminantPolynomial_even M s a K hs)
  rw [coeff_reflectPolynomial, hn.neg_one_pow] at h
  linear_combination (-1 / 2 : ℂ) * h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureStateLink
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The coherent enclosure state is the polynomial forward matrix -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState

theorem inputT_eq_comp (ell n : ℕ) (b : ℝ) :
    inputT ell n b = (boundaryLinear (scaledConstant ell n b)).comp variableScale := by
  have hc : C (Complex.I * (100000000 : ℝ)) =
      C Complex.I * C (100000000 : ℂ) := by norm_num [map_mul]
  simp only [inputT, boundaryLinear, scaledConstant, variableScale, add_comp,
    mul_comp, C_comp, X_comp, hc]
  ring

theorem boundaryForwardStep_scaled_comp (ell n : ℕ) (b Z : ℝ) (i j : Fin 2) :
    ((boundaryForwardStep (scaledMass ell) (scaledShift Z) (scaledConstant ell n b) i j).comp
      variableScale) =
      (!![inputT ell n b, inputS Z; -inputT ell n b,
        inputT ell n b - C ((100000000 * (ell + 5) : ℤ) : ℂ) - inputS Z] :
        Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [boundaryForwardStep, ← inputT_eq_comp, inputS, scaledShift, scaledMass]

/-- This identity connects the exact uncertain-coefficient recursion to the
parameter-uniform polynomial degree and parity theorems. -/
theorem polynomialState_matrix (ell : ℕ) (b Z : ℝ) (K : ℕ) (i j : Fin 2) :
    stateMatrix (polynomialState ell b Z K) i j =
      (boundaryForwardProduct (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) K i j).comp variableScale := by
  induction K generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [polynomialState, stateMatrix, boundaryForwardProduct]
  | succ K ih =>
    rw [polynomialState, polynomialStep_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih, boundaryForwardProduct,
      add_comp, mul_comp]
    rw [boundaryForwardStep_scaled_comp, boundaryForwardStep_scaled_comp]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureDeterminant
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural identities for the determinant enclosed by the certificate -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] polynomialState state

theorem rawDeterminant_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial (determinant ell) (rawDeterminant ell b Z) := by
  convert determinant_sound ell b Z hb hZ using 1
  all_goals try with_reducible_and_instances rfl
  simp only [rawDeterminant, reflectedHermitianPolynomial, hermitianPolynomial,
    stateMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaledMass, scaledShift]
  norm_cast

theorem conjugatePolynomial_comp_scale (p : Polynomial ℂ) :
    conjugatePolynomial (p.comp variableScale) = (conjugatePolynomial p).comp variableScale := by
  have hc : (starRingEnd ℂ) (100000000 : ℂ) = 100000000 :=
    map_ofNat (starRingEnd ℂ) 100000000
  simp [conjugatePolynomial, variableScale, Polynomial.map_comp, hc]

theorem sharpPolynomial_comp_scale (p : Polynomial ℂ) :
    sharpPolynomial (p.comp variableScale) = (sharpPolynomial p).comp variableScale := by
  rw [sharpPolynomial, conjugatePolynomial_comp_scale, comp_assoc, sharpPolynomial, comp_assoc]
  congr 1
  simp only [variableScale, mul_comp, C_comp, X_comp]
  ring

theorem hermitianPolynomial_comp_scale (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    hermitianPolynomial M s (fun a b => (T a b).comp variableScale) i j =
      (hermitianPolynomial M s T i j).comp variableScale := by
  simp only [hermitianPolynomial, conjugatePolynomial_comp_scale, add_comp, mul_comp,
    sub_comp, C_comp]

theorem reflectedHermitianPolynomial_comp_scale (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) :
    reflectedHermitianPolynomial M s (fun a b => (T a b).comp variableScale) i j =
      (reflectedHermitianPolynomial M s T i j).comp variableScale := by
  simp only [reflectedHermitianPolynomial, hermitianPolynomial_comp_scale,
    sharpPolynomial_comp_scale, add_comp]

theorem rawDeterminant_eq (ell : ℕ) (b Z : ℝ) :
    rawDeterminant ell b Z =
      (boundaryDeterminantPolynomial (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) 8).comp variableScale := by
  have hT : stateMatrix (polynomialState ell b Z 8) =
      fun i j => (boundaryForwardProduct (scaledMass ell) (scaledShift Z)
        (fun n => scaledConstant ell n b) 8 i j).comp variableScale := by
    apply Matrix.ext
    intro i j
    exact polynomialState_matrix ell b Z 8 i j
  simp only [rawDeterminant, hT, reflectedHermitianPolynomial_comp_scale,
    conjugatePolynomial_comp_scale, boundaryDeterminantPolynomial, sub_comp, mul_comp]

theorem rawDeterminant_degree (ell : ℕ) (b Z : ℝ) : (rawDeterminant ell b Z).natDegree ≤ 30 := by
  rw [rawDeterminant_eq]
  have h := boundaryDeterminantPolynomial_degree (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 (by decide) (by simp [scaledShift])
  calc
    _ ≤ (boundaryDeterminantPolynomial (scaledMass ell) (scaledShift Z)
      (fun n => scaledConstant ell n b) 8).natDegree * variableScale.natDegree := natDegree_comp_le
    _ ≤ 30 := by simpa [variableScale] using h

theorem rawDeterminant_coeff_im (ell : ℕ) (b Z : ℝ) (n : ℕ) :
    ((rawDeterminant ell b Z).coeff n).im = 0 := by
  rw [rawDeterminant_eq]
  simp only [variableScale, comp_C_mul_X_coeff]
  have hn : ((100000000 : ℂ) ^ n).im = 0 := by
    have he : (100000000 : ℂ) = ((100000000 : ℝ) : ℂ) := by norm_num
    rw [he, ← Complex.ofReal_pow]
    rfl
  rw [Complex.mul_im]
  rw [boundaryDeterminantPolynomial_coeff_im (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 n (by simp [scaledShift]), hn]
  ring

theorem rawDeterminant_coeff_odd (ell : ℕ) (b Z : ℝ) (n : ℕ) (hn : Odd n) :
    (rawDeterminant ell b Z).coeff n = 0 := by
  rw [rawDeterminant_eq]
  simp only [variableScale, comp_C_mul_X_coeff]
  rw [boundaryDeterminantPolynomial_coeff_odd (scaledMass ell) (scaledShift Z)
    (fun n => scaledConstant ell n b) 8 n (by simp [scaledShift]) hn, zero_mul]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerTransform
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sound homogeneous Horner transforms for the three certificate charts -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem chartNumerator_sound (U V : ℤ) :
    EnclosesPolynomial [coefficient U 0 0, coefficient V 0 0] (chartNumerator U V) := by
  refine ⟨(U : ℂ), C (V : ℂ), ?_, ?_, rfl⟩
  · simpa [constant] using coefficient_sound (constant_sound U) 0
  · exact constant_sound V

theorem chartDenominator_sound (J : ℤ) :
    EnclosesPolynomial [coefficient 1 0 0, coefficient J 0 0] (chartDenominator J) := by
  simpa [chartDenominator, chartNumerator] using chartNumerator_sound 1 J

theorem polynomialTransformAux_append (U V J : ℤ) (as bs : List ℂ)
    (qm : Polynomial ℂ × Polynomial ℂ) :
    polynomialTransformAux U V J (as ++ bs) qm =
      polynomialTransformAux U V J bs (polynomialTransformAux U V J as qm) := by
  induction as generalizing qm with
  | nil => rfl
  | cons a as ih => exact ih _

theorem polynomialTransformAux_second (U V J : ℤ) (as : List ℂ)
    (qm : Polynomial ℂ × Polynomial ℂ) :
    (polynomialTransformAux U V J as qm).2 = qm.2 * chartDenominator J ^ as.length := by
  induction as generalizing qm with
  | nil => simp [polynomialTransformAux]
  | cons a as ih =>
    rw [polynomialTransformAux, ih]
    simp only [List.length_cons, pow_succ]
    ring

theorem polynomialTransformAux_reverse (U V J : ℤ) (as : List ℂ) :
    (polynomialTransformAux U V J as.reverse (0, 1)).1 = homogeneousHorner U V J as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, polynomialTransformAux_append]
    simp only [polynomialTransformAux]
    rw [ih, polynomialTransformAux_second]
    simp only [one_mul, List.length_reverse, homogeneousHorner]
    ring

theorem transformAux_sound (U V J : ℤ) {as : List GaussianEnclosure} {zs : List ℂ}
    (has : List.Forall₂ (fun a z => a.Encloses z) as zs)
    {q m : EnclosurePolynomial} {Q M : Polynomial ℂ}
    (hq : EnclosesPolynomial q Q) (hm : EnclosesPolynomial m M) :
    EnclosesPolynomial (transformAux U V J as (q, m)).1
      (polynomialTransformAux U V J zs (Q, M)).1 ∧
    EnclosesPolynomial (transformAux U V J as (q, m)).2
      (polynomialTransformAux U V J zs (Q, M)).2 := by
  induction has generalizing q m Q M with
  | nil => exact ⟨hq, hm⟩
  | @cons a z as zs hz htail ih =>
    apply ih
    · exact addPolynomial_sound (mulPolynomial_sound hq (chartNumerator_sound U V))
        (mulPolynomial_sound hm ⟨z, 0, hz, rfl, by simp⟩)
    · exact mulPolynomial_sound hm (chartDenominator_sound J)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEvenCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Extracting the coherent determinant's even coefficients -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] rawDeterminant determinant state polynomialState

theorem evenCoefficients_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    List.Forall₂ (fun a z => a.Encloses z) (evenCoefficients ell) (evenValues ell b Z) := by
  rw [evenCoefficients, evenValues, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  intro j _
  have h := realPart_sound (coefficient_sound (rawDeterminant_sound ell b Z hb hZ) (2 * j))
  have hr : (((rawDeterminant ell b Z).coeff (2 * j)).re : ℂ) =
      (rawDeterminant ell b Z).coeff (2 * j) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (rawDeterminant_coeff_im ell b Z (2 * j)).symm
  rw [hr] at h
  exact h

attribute [local irreducible] transformAux polynomialTransformAux evenCoefficients evenValues

/-- The actual homogeneous transform is enclosed by precisely the list whose
sixteen coefficient inequalities were checked in the kernel. -/
theorem transformed_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (U V J : ℤ) :
    EnclosesPolynomial (transformed ell U V J)
      (homogeneousHorner U V J (evenValues ell b Z)) := by
  have h := transformAux_sound U V J (q := constant 0) (m := constant 1) (Q := 0) (M := 1)
    (List.forall₂_reverse_iff.mpr (evenCoefficients_sound ell b Z hb hZ))
    (by simpa using constant_sound 0) (by simpa using constant_sound 1)
  rw [polynomialTransformAux_reverse] at h
  exact h.1

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPositiveEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positive evaluation from the exact coefficient checks -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem positiveFirst16_spec (as : EnclosurePolynomial) (h : positiveFirst16 as = true)
    (n : ℕ) (hn : n < 16) :
    (as[n]?.getD zero).error < (as[n]?.getD zero).center.re := by
  have hh : ∀ j, j < 16 → (as[j]?.getD zero).error < (as[j]?.getD zero).center.re := by
    simpa [positiveFirst16, coefficientPositive, List.all_eq_true] using h
  exact hh n hn

theorem positiveFirst16_coefficients (as : EnclosurePolynomial) (p : Polynomial ℂ)
    (h : positiveFirst16 as = true) (hp : EnclosesPolynomial as p)
    (n : ℕ) (hn : n < 16) : 0 < (p.coeff n).re :=
  realPart_pos (coefficient_sound hp n) (positiveFirst16_spec as h n hn)

theorem eval_re_eq_sum16 (p : Polynomial ℂ) (hp : p.natDegree ≤ 15) (w : ℝ) :
    (p.eval (w : ℂ)).re = ∑ n ∈ Finset.range 16, (p.coeff n).re * w ^ n := by
  conv_lhs => rw [p.as_sum_range' 16 (by omega)]
  simp only [eval_finsetSum, eval_monomial, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hr : ((w : ℂ) ^ n).re = w ^ n := by
    rw [← Complex.ofReal_pow]
    rfl
  have hi : ((w : ℂ) ^ n).im = 0 := by
    rw [← Complex.ofReal_pow]
    rfl
  rw [Complex.mul_re, hr, hi]
  ring

/-- Every nonnegative evaluation is positive, including the constant endpoint. -/
theorem positive_eval_of_positiveFirst16 (as : EnclosurePolynomial) (p : Polynomial ℂ)
    (h : positiveFirst16 as = true) (hp : EnclosesPolynomial as p)
    (hdeg : p.natDegree ≤ 15) (w : ℝ) (hw : 0 ≤ w) : 0 < (p.eval (w : ℂ)).re := by
  rw [eval_re_eq_sum16 p hdeg w]
  apply Finset.sum_pos'
  · intro n hn
    exact mul_nonneg (positiveFirst16_coefficients as p h hp n (Finset.mem_range.mp hn)).le
      (pow_nonneg hw n)
  · refine ⟨0, by simp, ?_⟩
    simpa using positiveFirst16_coefficients as p h hp 0 (by decide)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree and rational-substitution identity for the chart transform -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

theorem chartNumerator_degree (U V : ℤ) : (chartNumerator U V).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem chartDenominator_degree (J : ℤ) : (chartDenominator J).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem homogeneousHorner_cons_degree (U V J : ℤ) (a : ℂ) (as : List ℂ) :
    (homogeneousHorner U V J (a :: as)).natDegree ≤ as.length := by
  induction as generalizing a with
  | nil => simp [homogeneousHorner]
  | cons b as ih =>
    change (C a * chartDenominator J ^ (b :: as).length +
      chartNumerator U V * homogeneousHorner U V J (b :: as)).natDegree ≤ (b :: as).length
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_pow_le_of_le _ (chartDenominator_degree J)).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    · exact natDegree_mul_le.trans ((add_le_add (chartNumerator_degree U V) (ih b)).trans (by simp; omega))

theorem homogeneousHorner_degree (U V J : ℤ) (as : List ℂ) :
    (homogeneousHorner U V J as).natDegree ≤ as.length - 1 := by
  cases as with
  | nil => simp [homogeneousHorner]
  | cons a as => simpa using homogeneousHorner_cons_degree U V J a as

theorem homogeneousHorner_eval (U V J : ℤ) (as : List ℂ) (x : ℂ)
    (hd : (chartDenominator J).eval x ≠ 0) :
    (homogeneousHorner U V J as).eval x =
      (chartDenominator J).eval x ^ (as.length - 1) *
        (coefficientPolynomial as).eval ((chartNumerator U V).eval x / (chartDenominator J).eval x) := by
  induction as with
  | nil => simp [homogeneousHorner, coefficientPolynomial]
  | cons a as ih =>
    cases as with
    | nil => simp [homogeneousHorner, coefficientPolynomial]
    | cons b as =>
      conv_lhs => rw [homogeneousHorner]
      simp only [eval_add, eval_mul, eval_C, eval_pow, List.length_cons]
      rw [ih]
      simp only [coefficientPolynomial, eval_add, eval_C, eval_mul, eval_X,
        List.length_cons, Nat.add_sub_cancel]
      field_simp [hd]
      ring

attribute [local irreducible] GaussianEnclosure.EnclosesPolynomial
  homogeneousHorner evenValues transformed

/-- Each of the three exact certificate charts is strictly positive on its
nonnegative parameter half-line, throughout the actual parameter box. -/
theorem homogeneousHorner_positive (ell : Fin 4) (b Z w : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hw : 0 ≤ w) (U V J : ℤ)
    (hcert : positiveFirst16 (transformed ell U V J) = true) :
    0 < ((homogeneousHorner U V J (evenValues ell b Z)).eval (w : ℂ)).re := by
  apply positive_eval_of_positiveFirst16 _ _ hcert (transformed_sound ell b Z hb hZ U V J)
  · have hd := homogeneousHorner_degree U V J (evenValues ell b Z)
    simpa [evenValues] using hd
  · exact hw

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEvenPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering the raw determinant from its sixteen even coefficients -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] rawDeterminant determinant state polynomialState

theorem coefficientPolynomial_coeff (as : List ℂ) (n : ℕ) :
    (coefficientPolynomial as).coeff n = as[n]?.getD 0 := by
  induction as generalizing n with
  | nil => simp [coefficientPolynomial]
  | cons a as ih =>
    cases n with
    | zero => simp [coefficientPolynomial]
    | succ n => simp [coefficientPolynomial, coeff_X_mul, ih]

theorem coefficientPolynomial_evenValues (ell : ℕ) (b Z : ℝ) (n : ℕ) :
    (coefficientPolynomial (evenValues ell b Z)).coeff n =
      (rawDeterminant ell b Z).coeff (2 * n) := by
  rw [coefficientPolynomial_coeff]
  by_cases hn : n < 16
  · simp only [evenValues, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some]
  · have hn' : (List.range 16)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp only [evenValues, List.getElem?_map, hn', Option.map_none, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt ((rawDeterminant_degree ell b Z).trans_lt (by omega))).symm

theorem rawDeterminant_eq_expand_even (ell : ℕ) (b Z : ℝ) :
    expand ℂ 2 (coefficientPolynomial (evenValues ell b Z)) = rawDeterminant ell b Z := by
  ext n
  rw [coeff_expand (by decide : 0 < 2)]
  split_ifs with hd
  · rw [coefficientPolynomial_evenValues]
    congr 1
    omega
  · rcases Nat.even_or_odd n with he | ho
    · exact (hd he.two_dvd).elim
    · exact (rawDeterminant_coeff_odd ell b Z n ho).symm

theorem rawDeterminant_eval_square (ell : ℕ) (b Z v : ℝ) :
    (rawDeterminant ell b Z).eval (v : ℂ) =
      (coefficientPolynomial (evenValues ell b Z)).eval ((v ^ 2 : ℝ) : ℂ) := by
  rw [← rawDeterminant_eq_expand_even, expand_eval]
  norm_cast

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryChartCover
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The three positive half-line charts cover every squared frequency -/

namespace DefocusingNLS.BoundaryCertificate

theorem nonnegative_chart_cover (w : ℝ) (hw : 0 ≤ w) :
    (∃ t : ℝ, 0 ≤ t ∧ w = t / (1 + t)) ∨
    (∃ t : ℝ, 0 ≤ t ∧ w = (1 + 10 * t) / (1 + t)) ∨
    (∃ t : ℝ, 0 ≤ t ∧ w = 10 + t) := by
  by_cases h₁ : w < 1
  · left
    refine ⟨w / (1 - w), div_nonneg hw (by linarith), ?_⟩
    have hd : 1 - w ≠ 0 := by linarith
    have ht : 1 + w / (1 - w) ≠ 0 := by positivity
    field_simp
    ring
  · by_cases h₁₀ : w < 10
    · right; left
      refine ⟨(w - 1) / (10 - w), div_nonneg (by linarith) (by linarith), ?_⟩
      have hd : 10 - w ≠ 0 := by linarith
      have hq : 0 ≤ (w - 1) / (10 - w) := div_nonneg (by linarith) (by linarith)
      have ht : 1 + (w - 1) / (10 - w) ≠ 0 := by linarith
      field_simp
      ring
    · right; right
      exact ⟨w - 10, by linarith, by ring⟩

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryDeterminantPositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positivity of the coherent raw boundary determinant -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] GaussianEnclosure.EnclosesPolynomial
  rawDeterminant evenValues homogeneousHorner transformed

theorem certificate_second (ell : Fin 4) : positiveFirst16 (transformed ell 1 10 1) = true := by
  fin_cases ell
  · exact row_zero_second_positive
  · exact row_one_second_positive
  · exact row_two_second_positive
  · exact row_three_second_positive

theorem certificate_third (ell : Fin 4) : positiveFirst16 (transformed ell 10 1 0) = true := by
  fin_cases ell
  · exact row_zero_third_positive
  · exact row_one_third_positive
  · exact row_two_third_positive
  · exact row_three_third_positive

theorem chart_value_positive (ell : Fin 4) (b Z t : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (ht : 0 ≤ t) (U V J : ℤ) (hd : 0 < 1 + (J : ℝ) * t)
    (hcert : positiveFirst16 (transformed ell U V J) = true) :
    0 < ((coefficientPolynomial (evenValues ell b Z)).eval
      ((((U : ℝ) + (V : ℝ) * t) / (1 + (J : ℝ) * t) : ℝ) : ℂ)).re := by
  have hn : (chartNumerator U V).eval (t : ℂ) = ((((U : ℝ) + (V : ℝ) * t) : ℝ) : ℂ) := by
    simp [chartNumerator]
    ring
  have hden : (chartDenominator J).eval (t : ℂ) = (((1 + (J : ℝ) * t) : ℝ) : ℂ) := by
    simp [chartDenominator]
    ring
  have hden0 : (chartDenominator J).eval (t : ℂ) ≠ 0 := by
    rw [hden]
    exact Complex.ofReal_ne_zero.mpr hd.ne'
  have h := homogeneousHorner_positive ell b Z t hb hZ ht U V J hcert
  rw [homogeneousHorner_eval U V J _ _ hden0, hn, hden] at h
  have hlen : (evenValues ell b Z).length - 1 = 15 := by simp [evenValues]
  rw [hlen, ← Complex.ofReal_div, ← Complex.ofReal_pow] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact pos_of_mul_pos_right h (pow_nonneg hd.le 15)

/-- The entire parameter box, including repeated coherent occurrences of b,Z,
has strictly positive determinant at every real frequency. -/
theorem rawDeterminant_positive (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    0 < ((rawDeterminant ell b Z).eval (v : ℂ)).re := by
  rw [rawDeterminant_eval_square]
  rcases nonnegative_chart_cover (v ^ 2) (sq_nonneg v) with h | h | h
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 0 1 1
      (by norm_num <;> linarith) (certificate_first ell)
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 1 10 1
      (by norm_num <;> linarith) (certificate_second ell)
  · obtain ⟨t, ht, he⟩ := h
    rw [he]
    simpa using chart_value_positive ell b Z t hb hZ ht 10 1 0
      (by norm_num) (certificate_third ell)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryDiagonalCertificate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A positive first diagonal value for the boundary Hermitian matrix -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem firstDiagonal_zero_positive (ell : Fin 4) :
    ((firstDiagonal ell)[0]?.getD zero).error <
      ((firstDiagonal ell)[0]?.getD zero).center.re := by
  fin_cases ell <;> decide +kernel

attribute [local irreducible] state polynomialState

theorem rawFirstDiagonal_sound (ell : ℕ) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    EnclosesPolynomial (firstDiagonal ell) (rawFirstDiagonal ell b Z) := by
  obtain ⟨hx₀, _, hy₀, _⟩ := state_sound ell b Z hb hZ 8
  have h := symmetrize_sound (hermitian_sound ell _ (inputS_sound Z hZ) hx₀ hy₀ hx₀ hy₀)
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp [firstDiagonal, rawFirstDiagonal, reflectedHermitianPolynomial, hermitianPolynomial, stateMatrix, scaledMass, scaledShift])

attribute [local irreducible] EnclosesPolynomial firstDiagonal rawFirstDiagonal

theorem rawFirstDiagonal_at_zero_pos (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    0 < ((rawFirstDiagonal ell b Z).eval 0).re := by
  rw [← coeff_zero_eq_eval_zero]
  exact realPart_pos (coefficient_sound (rawFirstDiagonal_sound ell b Z hb hZ) 0)
    (firstDiagonal_zero_positive ell)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryFormEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Evaluation of the certified Hermitian polynomial -/

open Polynomial Matrix

namespace DefocusingNLS

theorem sharpPolynomial_eval_real (p : Polynomial ℂ) (v : ℝ) :
    (sharpPolynomial p).eval (v : ℂ) = star (p.eval ((-v : ℝ) : ℂ)) := by
  simp only [sharpPolynomial, eval_comp, eval_mul, eval_C, eval_X]
  simpa using conjugatePolynomial_eval_real p (-v)

theorem hermitianPolynomial_eval (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : ℝ) (i j : Fin 2) :
    (hermitianPolynomial M s T i j).eval (v : ℂ) =
      forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j := by
  simp only [hermitianPolynomial, eval_add, eval_mul, eval_sub, eval_C,
    conjugatePolynomial_eval_real, forwardFormEntry]

theorem forwardFormEntry_conjugate (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    star (forwardFormEntry M s T i j) =
      forwardFormEntry M (star s) (fun a b => star (T a b)) i j := by
  simp only [forwardFormEntry, star_add, star_mul, star_sub,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Reflection of the polynomial is exactly the second conjugate channel. -/
theorem reflectedHermitianPolynomial_eval (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : ℝ) (i j : Fin 2) :
    (reflectedHermitianPolynomial M s T i j).eval (v : ℂ) =
      forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j +
      forwardFormEntry M (star s) (fun a b => star ((T a b).eval ((-v : ℝ) : ℂ))) i j := by
  rw [reflectedHermitianPolynomial, eval_add, sharpPolynomial_eval_real,
    hermitianPolynomial_eval, hermitianPolynomial_eval]
  exact congrArg (fun z => forwardFormEntry M s (fun a b => (T a b).eval (v : ℂ)) i j + z)
    (forwardFormEntry_conjugate M s (fun a b => (T a b).eval ((-v : ℝ) : ℂ)) i j)

theorem reflectedHermitianPolynomial_eval_diagonal (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hs : s.re = 0) (v : ℝ) (i : Fin 2) :
    (reflectedHermitianPolynomial M s T i i).eval (v : ℂ) =
      (((reflectedHermitianPolynomial M s T i i).eval (v : ℂ)).re : ℂ) := by
  have h := congrArg (fun p : Polynomial ℂ => p.eval (v : ℂ))
    (reflectedHermitian_conjugate_transpose M s T hs i i)
  rw [conjugatePolynomial_eval_real] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPositiveForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The certified boundary matrix is positive definite -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState state

theorem rawBoundaryEntry_diagonal (ell : ℕ) (b Z v : ℝ) (i : Fin 2) :
    rawBoundaryEntry ell b Z v i i = ((rawBoundaryEntry ell b Z v i i).re : ℂ) :=
  reflectedHermitianPolynomial_eval_diagonal _ _ _ (by simp [scaledShift]) v i

theorem rawBoundaryEntry_continuous (ell : ℕ) (b Z : ℝ) (i j : Fin 2) :
    Continuous (fun v => rawBoundaryEntry ell b Z v i j) :=
  (reflectedHermitianPolynomial (scaledMass ell) (scaledShift Z)
    (stateMatrix (polynomialState ell b Z 8)) i j).continuous.comp Complex.continuous_ofReal

theorem rawBoundaryEntry_determinant (ell : ℕ) (b Z v : ℝ) :
    ((rawDeterminant ell b Z).eval (v : ℂ)).re =
      (rawBoundaryEntry ell b Z v 0 0).re * (rawBoundaryEntry ell b Z v 1 1).re -
        Complex.normSq (rawBoundaryEntry ell b Z v 0 1) := by
  simp only [rawDeterminant, eval_sub, eval_mul, conjugatePolynomial_eval_real]
  change (rawBoundaryEntry ell b Z v 0 0 * rawBoundaryEntry ell b Z v 1 1 -
    rawBoundaryEntry ell b Z v 0 1 * star (rawBoundaryEntry ell b Z v 0 1)).re = _
  rw [rawBoundaryEntry_diagonal ell b Z v 0, rawBoundaryEntry_diagonal ell b Z v 1]
  simp [Complex.mul_re, Complex.normSq_apply]

theorem rawBoundaryEntry_leading_pos (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (v : ℝ) : 0 < (rawBoundaryEntry ell b Z v 0 0).re := by
  have hdet (t : ℝ) : 0 <
      (rawBoundaryEntry ell b Z t 0 0).re * (rawBoundaryEntry ell b Z t 1 1).re -
        Complex.normSq (rawBoundaryEntry ell b Z t 0 1) := by
    rw [← rawBoundaryEntry_determinant]
    exact rawDeterminant_positive ell b Z t hb hZ
  have hzero : 0 < (rawBoundaryEntry ell b Z 0 0 0).re := by
    simpa only [rawBoundaryEntry, rawFirstDiagonal, Complex.ofReal_zero] using
      rawFirstDiagonal_at_zero_pos ell b Z hb hZ
  exact positive_leading_coefficient_of_det
    (fun t => (rawBoundaryEntry ell b Z t 0 0).re)
    (fun t => (rawBoundaryEntry ell b Z t 1 1).re)
    (fun t => rawBoundaryEntry ell b Z t 0 1)
    (Complex.continuous_re.comp (rawBoundaryEntry_continuous ell b Z 0 0)) hdet 0 hzero v

/-- A direct positivity statement for the two actual evaluated forward forms. -/
theorem evaluated_boundary_cones_pos (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone (scaledMass ell) (scaledShift Z)
      (fun i j => ((stateMatrix (polynomialState ell b Z 8)) i j).eval (v : ℂ)) w +
      matrixCone (scaledMass ell) (star (scaledShift Z))
      (fun i j => star (((stateMatrix (polynomialState ell b Z 8)) i j).eval
        ((-v : ℝ) : ℂ))) w := by
  have he (i j : Fin 2) : rawBoundaryEntry ell b Z v i j =
      forwardFormEntry (scaledMass ell) (scaledShift Z)
        (fun a c => ((stateMatrix (polynomialState ell b Z 8)) a c).eval (v : ℂ)) i j +
      forwardFormEntry (scaledMass ell) (star (scaledShift Z))
        (fun a c => star (((stateMatrix (polynomialState ell b Z 8)) a c).eval
          ((-v : ℝ) : ℂ))) i j :=
    reflectedHermitianPolynomial_eval _ _ _ v i j
  apply positive_sum_matrixCone _ _ _ _ _ (by simp [scaledShift])
    (by simp [scaledShift]) _ _ w hw
  · simpa only [he, Complex.add_re] using rawBoundaryEntry_leading_pos ell b Z hb hZ v
  · simpa only [rawBoundaryEntry_determinant, he, Complex.add_re] using
      rawDeterminant_positive ell b Z v hb hZ

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryForwardScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Removal of the integer scaling in the boundary certificate -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

theorem inputT_eval_scaled (ell n : ℕ) (b v : ℝ) :
    (inputT ell n b).eval (v : ℂ) =
      (100000000 : ℂ) * (boundaryQ ell b v + n) := by
  simp only [inputT, eval_add, eval_C, eval_mul, eval_X, boundaryQ, inputReal]
  push_cast
  ring

attribute [local irreducible] polynomialState

theorem polynomialState_eval_scaled (ell : ℕ) (b Z v : ℝ) (N : ℕ) (i j : Fin 2) :
    ((stateMatrix (polynomialState ell b Z N)) i j).eval (v : ℂ) =
      (100000000 : ℂ) ^ N * forwardProduct (ell + 5) (Complex.I * Z)
        (boundaryQ ell b v) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [polynomialState, stateMatrix, forwardProduct]
  | succ N ih =>
    rw [polynomialState, polynomialStep_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_mul, ih]
    have ht := inputT_eval_scaled ell N b v
    fin_cases i <;> fin_cases j <;>
      simp [forwardProduct, forwardMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        eval_sub, eval_neg, eval_C, inputS, ht, pow_succ] <;> ring

theorem forwardProduct_conjugate (M : ℝ) (s q : ℂ) (N : ℕ) (i j : Fin 2) :
    star (forwardProduct (M : ℂ) s q N i j) =
      forwardProduct (M : ℂ) (star s) (star q) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [forwardProduct]
  | succ N ih =>
    simp only [forwardProduct, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul, ih]
    have hs (a c : Fin 2) : star (forwardMatrix (M : ℂ) s (q + N) a c) =
        forwardMatrix (M : ℂ) (star s) (star q + N) a c := by
      fin_cases a <;> fin_cases c <;> simp [forwardMatrix]
    rw [hs, hs]
    ring

theorem boundaryQ_conjugate (ell : ℕ) (b v : ℝ) :
    star (boundaryQ ell b (-v)) = boundaryQ ell (-b) v := by
  simp only [boundaryQ, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

theorem coneForm_scale_parameters (h M : ℝ) (s B C : ℂ) :
    coneForm (h * M) ((h : ℂ) * s) B C = h * coneForm M s B C := by
  simp only [coneForm, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem matrixCone_real_scaling (h a M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    matrixCone (h * M) ((h : ℂ) * s) ((a : ℂ) • T) w =
      h * a ^ 2 * matrixCone M s T w := by
  simp only [matrixCone, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [coneForm_scale, coneForm_scale_parameters]
  simp only [Complex.normSq_ofReal]
  ring

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryMatchingExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exclusion of matching zeros on the left counting boundary -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState

theorem boundary_forward_cones_pos (ell : Fin 4) (b Z v : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    0 < matrixCone (ell + 5) (Complex.I * Z)
      (forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8) w +
      matrixCone (ell + 5) (-Complex.I * Z)
      (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8) w := by
  have hp := evaluated_boundary_cones_pos ell b Z v hb hZ w hw
  have h₁ : (fun i j => ((stateMatrix (polynomialState ell b Z 8)) i j).eval (v : ℂ)) =
      (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) •
        forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8 := by
    apply Matrix.ext
    intro i j
    change _ = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) *
      forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8 i j
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
      polynomialState_eval_scaled ell b Z v 8 i j
  have h₂ : (fun i j => star (((stateMatrix (polynomialState ell b Z 8)) i j).eval
      ((-v : ℝ) : ℂ))) = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) •
        forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 := by
    apply Matrix.ext
    intro i j
    change _ = (((100000000 : ℝ) ^ 8 : ℝ) : ℂ) *
      forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 i j
    have hc := forwardProduct_conjugate (((ell : ℕ) : ℝ) + 5) (Complex.I * Z)
      (boundaryQ ell b (-v)) 8 i j
    push_cast at hc
    rw [polynomialState_eval_scaled, star_mul, hc, boundaryQ_conjugate]
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_comm (Z : ℂ) (-Complex.I)]
    exact mul_comm (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8 i j)
      ((100000000 : ℂ) ^ 8)
  have hM : scaledMass ell = (100000000 : ℝ) * ((ell : ℝ) + 5) := by
    simp [scaledMass]
  have hs : scaledShift Z = (100000000 : ℂ) * (Complex.I * Z) := by
    simp [scaledShift]
    ring
  have hs' : star (scaledShift Z) = (100000000 : ℂ) * (-Complex.I * Z) := by
    rw [hs]
    simp
  have hscale (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
    matrixCone_real_scaling (100000000 : ℝ) ((100000000 : ℝ) ^ 8)
      ((ell : ℝ) + 5) s T w
  simp only [Complex.ofReal_ofNat] at hscale
  rw [h₁, h₂, hM, hs', hs, hscale, hscale] at hp
  have ha : 0 < (100000000 : ℝ) * ((100000000 : ℝ) ^ 8) ^ 2 := by positivity
  exact pos_of_mul_pos_right (by simpa only [mul_add] using hp) ha.le

theorem boundaryQ_add_nat_ne_zero (ell n : ℕ) (b v : ℝ) :
    boundaryQ ell b v + n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [boundaryQ, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, mul_zero,
    sub_zero, Complex.zero_re] at hr
  have he : (16 : ℝ) * ell + 32 * n = 1 := by linarith
  have hi : (16 : ℤ) * ell + 32 * n = 1 := by exact_mod_cast he
  omega

theorem boundaryQ_sub_mass_add_nat_ne_zero (ell n : ℕ) (b v : ℝ) :
    boundaryQ ell b v - (ell + 5) + n ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [boundaryQ, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, mul_zero, sub_zero,
    Complex.zero_re] at hr
  norm_num at hr
  have he : (32 : ℝ) * n = 16 * ell + 161 := by linarith
  have hi : (32 : ℤ) * n = 16 * ell + 161 := by exact_mod_cast he
  omega

theorem boundaryQ_pochhammer_ne_zero (ell N : ℕ) (b v : ℝ) :
    (ascPochhammer ℂ N).eval (boundaryQ ell b v) ≠ 0 ∧
    (ascPochhammer ℂ N).eval (boundaryQ ell b v - (ell + 5)) ≠ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [ascPochhammer_succ_eval, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨ih.1, boundaryQ_add_nat_ne_zero ell N b v⟩,
      ⟨ih.2, boundaryQ_sub_mass_add_nat_ne_zero ell N b v⟩⟩

/-- No member of the actual tail homotopy has a matching zero on the left
counting boundary. The only assumptions are the certified parameter box and
the homotopy parameter interval. -/
theorem matchingHomotopy_left_boundary_ne_zero (ell : Fin 4) (b Z v ρ : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    matchingColumnDeterminant
      (matchingHomotopyColumn (ell + 5) 8 (Complex.I * Z) ρ (boundaryQ ell b v))
      (matchingHomotopyColumn (ell + 5) 8 (-Complex.I * Z) ρ (boundaryQ ell (-b) v)) ≠ 0 := by
  have hZ0 : Z ≠ 0 := by intro hz; rw [hz] at hZ; norm_num at hZ
  have hq (b' : ℝ) : (boundaryQ ell b' v).re = -(1 / 32 : ℝ) + (ell : ℝ) / 2 := by
    simp [boundaryQ]
    ring
  apply matchingColumnDeterminant_ne_zero_of_forward_forms (ell + 5)
    (Complex.I * Z) (-Complex.I * Z)
    (forwardProduct (ell + 5) (Complex.I * Z) (boundaryQ ell b v) 8)
    (forwardProduct (ell + 5) (-Complex.I * Z) (boundaryQ ell (-b) v) 8)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _
      (boundaryQ_pochhammer_ne_zero ell 8 b v).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (boundaryQ_pochhammer_ne_zero ell 8 b v).2)
  · exact matchingHomotopyColumn_ne_zero_of_factors _ _ _ _ _
      (boundaryQ_pochhammer_ne_zero ell 8 (-b) v).1
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (boundaryQ_pochhammer_ne_zero ell 8 (-b) v).2)
  · exact forward_matchingHomotopyColumn_cone (-(1 / 32)) ell 8 _ _ ρ (by rfl) (by decide)
      (hq b) (by simp) (by simpa using hZ0) hρ hρ1
  · exact forward_matchingHomotopyColumn_cone (-(1 / 32)) ell 8 _ _ ρ (by rfl) (by decide)
      (hq (-b)) (by simp) (by simpa using hZ0) hρ hρ1
  · exact boundary_forward_cones_pos ell b Z v hb hZ

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCountingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform zero-free counting boundary for the true tail homotopy -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn matchingColumnDeterminant

theorem spectralHomotopyDeterminant_left (ell : Fin 4) (b Z ρ : ℝ) (z : ℂ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : z.re = -(1 / 32 : ℝ)) :
    spectralHomotopyDeterminant ell b Z ρ z ≠ 0 := by
  have hq (h : ℝ) : spectralQ ell h b z = BoundaryCertificate.boundaryQ ell (h * b) z.im := by
    apply Complex.ext <;>
      simp [spectralQ, BoundaryCertificate.boundaryQ, hz, Complex.mul_re, Complex.mul_im]
    all_goals ring
  simpa only [spectralHomotopyDeterminant, hq, one_mul, neg_one_mul] using
    BoundaryCertificate.matchingHomotopy_left_boundary_ne_zero ell b Z z.im ρ hb hZ hρ hρ1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy in the actual spectral variable -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn spectralHomotopyDeterminant

theorem analyticAt_spectralQ (ell : ℕ) (h b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (spectralQ ell h b) z := by
  unfold spectralQ
  fun_prop

theorem spectralQ_re (ell : ℕ) (h b : ℝ) (z : ℂ) :
    (spectralQ ell h b z).re = z.re + (ell : ℝ) / 2 := by simp [spectralQ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEndpointMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing normalization preserves zero multiplicities -/

open Filter Topology

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn normalizedMatchingC slowBoundaryColumn

theorem spectralTailNormalization_analytic_ne_zero (ell : ℕ) (h b Z : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (spectralTailNormalization ell h b Z) z ∧
      spectralTailNormalization ell h b Z z ≠ 0 := by
  have hq : -(1 / 32 : ℝ) ≤ (spectralQ ell h b z).re - (ell : ℝ) / 2 := by
    rw [spectralQ_re]
    linarith
  have h := analyticAt_matchingTailScalar ell 8 ((h : ℂ) * Complex.I * Z)
    (spectralQ ell h b z) (by decide) hq (by simp) (by simpa using mul_ne_zero hh hZ)
  exact ⟨h.1.comp (analyticAt_spectralQ ell _ b z), h.2⟩

theorem spectralHomotopy_endpoint_factor (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    spectralHomotopyDeterminant ell b Z 1 z =
      (spectralTailNormalization ell 1 b Z z * spectralTailNormalization ell (-1) b Z z) *
        spectralSlowDeterminant ell b Z z := by
  have he : ell + 5 + 1 = ell + 6 := by omega
  have hq (h : ℝ) : -1 < (spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hp : normalizedMatchingC (spectralQ ell 1 b z) (ell + 6)
      ((1 : ℂ) * Complex.I * Z) 8 ≠ 0 := by
    intro h
    have hn := (spectralTailNormalization_analytic_ne_zero ell 1 b Z z
      (by norm_num) hZ hz).2
    exact hn (by simp only [spectralTailNormalization, Complex.ofReal_one, h, inv_zero])
  have hm : normalizedMatchingC (spectralQ ell (-1) b z) (ell + 6)
      ((-1 : ℂ) * Complex.I * Z) 8 ≠ 0 := by
    intro h
    have hn := (spectralTailNormalization_analytic_ne_zero ell (-1) b Z z
      (by norm_num) hZ hz).2
    exact hn (by simp only [spectralTailNormalization, Complex.ofReal_neg,
      Complex.ofReal_one, h, inv_zero])
  simp only [one_mul, neg_one_mul] at hp hm
  unfold spectralHomotopyDeterminant
  rw [matchingHomotopyColumn_one (ell + 5) 8 (Complex.I * Z)
    (spectralQ ell 1 b z) (by decide) (hq 1) (by simp) (by simpa using hZ)
    (by simpa only [he] using hp)]
  rw [matchingHomotopyColumn_one (ell + 5) 8 (-Complex.I * Z)
    (spectralQ ell (-1) b z) (by decide) (hq (-1)) (by simp) (by simpa using hZ)
    (by simpa only [he] using hm), matchingColumnDeterminant_smul]
  simp only [spectralSlowDeterminant, spectralTailNormalization, he,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_OutgoingHalfPlaneCount
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Numerical outgoing counts in the full counting half-plane -/

open Set

namespace DefocusingNLS

theorem spectralSlowDeterminant_ne_zero_of_endpoint (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re)
    (hn : spectralHomotopyDeterminant ell b Z 1 z ≠ 0) :
    spectralSlowDeterminant ell b Z z ≠ 0 := by
  intro h
  exact hn (by rw [spectralHomotopy_endpoint_factor ell b Z z hZ hz, h, mul_zero])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeLowAngularSpectrum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The low angular outgoing counts on the manuscript's parameter disk -/

open Set

namespace DefocusingNLS

theorem spectralSlowDeterminant_left_ne_zero (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2)
    (z : ℂ) (hz : z.re = -(1 / 32 : ℝ)) : spectralSlowDeterminant ell b Z z ≠ 0 := by
  have hZ0 : Z ≠ 0 := by intro h; norm_num [h] at hZ
  exact spectralSlowDeterminant_ne_zero_of_endpoint ell b Z z hZ0 hz.ge
    (spectralHomotopyDeterminant_left ell b Z 1 z hb hZ (by norm_num) le_rfl hz)

theorem closedCountingHalfPlaneZeroCount_eq_open_oai (ell : Fin 4) (b Z : ℝ)
    (hb : |100000000 * b - 33477607| ≤ 2) (hZ : |100000000 * Z - 270506819| ≤ 2) :
    closedCountingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) =
      countingHalfPlaneZeroCount (spectralSlowDeterminant ell b Z) := by
  classical
  unfold closedCountingHalfPlaneZeroCount countingHalfPlaneZeroCount
  rw [tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro z
  by_cases ho : -(1 / 32 : ℝ) < z.re
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left ho, ite_eq_left ho.le]
  · by_cases hc : -(1 / 32 : ℝ) ≤ z.re
    · have he : z.re = -(1 / 32 : ℝ) := le_antisymm (le_of_not_gt ho) hc
      have hz : analyticOrderAt (spectralSlowDeterminant ell b Z) z = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (spectralSlowDeterminant_left_ne_zero ell b Z hb hZ z he))
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hc, ite_eq_right ho, hz]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hc, ite_eq_right ho]

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open_oai := @OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open_oai
