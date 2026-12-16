-- Prove2me | solution 1 for Chemotaxis.Paper3.exists_fluxExpansionL2Data_of_strong_slice_generalM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:06:22.458794+00:00
-- url     : https://prove2.me/submissions/a0c2dbae-11de-4c94-9675-91e38ba5e0d2

import Definitions.hex_f5.hex_83.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2
import Definitions.hex_73.hex_67.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionL2GeneralM
import Definitions.hex_30.hex_72.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
import Definitions.hex_c9.hex_e7.Def_Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
import Definitions.hex_62.hex_92.Def_Chemotaxis_Paper3_IntervalDomainSignalC2Transfer
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerFactor_nonneg (p : CM2Params) (uStar : ℝ) :
    0 ≤ paper3FluxExpansionPowerFactor p uStar :=
  zero_le_one.trans (paper3FluxExpansionPowerFactor_one_le p uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FluxExpansionPowerCeiling_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < paper3FluxExpansionPowerCeiling p uStar := by
  unfold paper3FluxExpansionPowerCeiling
  have hR : 0 ≤ 3 * uStar / 2 := by positivity
  linarith [Real.rpow_nonneg hR p.m]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The positive-strip power increment is controlled by the fixed Route-A
factor times the underlying population increment. -/
theorem paper3FluxExpansionPower_sub_le_factor_mul
    (p : CM2Params) {uStar x M : ℝ} (huStar : 0 < uStar)
    (hx : x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hxM : |x - uStar| ≤ M) :
    |x ^ p.m - uStar ^ p.m| ≤ paper3FluxExpansionPowerFactor p uStar * M := by
  have hc : 0 < uStar / 2 := by linarith
  have huI : uStar ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    constructor <;> linarith
  have hlip := Chemotaxis.Paper2.rpow_lipschitz_on_pos_Icc
    p.hm hc hx huI
  have hpower :
      powerLip p.m (uStar / 2) (3 * uStar / 2) ≤
        paper3FluxExpansionPowerFactor p uStar := by
    exact le_max_right _ _
  calc
    |x ^ p.m - uStar ^ p.m| ≤
        powerLip p.m (uStar / 2) (3 * uStar / 2) * |x - uStar| := by
      simpa [powerLip] using hlip
    _ ≤ paper3FluxExpansionPowerFactor p uStar * |x - uStar| :=
      mul_le_mul_of_nonneg_right hpower (abs_nonneg _)
    _ ≤ paper3FluxExpansionPowerFactor p uStar * M :=
      mul_le_mul_of_nonneg_left hxM
        (paper3FluxExpansionPowerFactor_nonneg p uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The real-power chain-rule coefficient is uniformly bounded by the same
fixed factor on the positive strip. -/
theorem paper3FluxExpansionPower_derivativeCoeff_le_factor
    (p : CM2Params) {uStar x : ℝ} (huStar : 0 < uStar)
    (hx : x ∈ Set.Icc (uStar / 2) (3 * uStar / 2)) :
    |p.m * x ^ (p.m - 1)| ≤ paper3FluxExpansionPowerFactor p uStar := by
  have hc : 0 < uStar / 2 := by linarith
  have hxpos : 0 < x := hc.trans_le hx.1
  have hRpos : 0 < 3 * uStar / 2 := by positivity
  have hpow : x ^ (p.m - 1) ≤
      (uStar / 2) ^ (p.m - 1) + (3 * uStar / 2) ^ (p.m - 1) := by
    rcases le_or_gt 1 p.m with hm1 | hm1
    · have hmono : x ^ (p.m - 1) ≤ (3 * uStar / 2) ^ (p.m - 1) :=
        Real.rpow_le_rpow hxpos.le hx.2 (by linarith)
      linarith [Real.rpow_nonneg hc.le (p.m - 1)]
    · have hmono : x ^ (p.m - 1) ≤ (uStar / 2) ^ (p.m - 1) :=
        Real.rpow_le_rpow_of_nonpos hc hx.1 (by linarith)
      linarith [Real.rpow_nonneg hRpos.le (p.m - 1)]
  calc
    |p.m * x ^ (p.m - 1)| =
        p.m * x ^ (p.m - 1) := by
      rw [abs_of_nonneg]
      exact mul_nonneg p.hm.le (Real.rpow_nonneg hxpos.le _)
    _ ≤ powerLip p.m (uStar / 2) (3 * uStar / 2) := by
      exact mul_le_mul_of_nonneg_left hpow p.hm.le
    _ ≤ paper3FluxExpansionPowerFactor p uStar := le_max_right _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Multiplying the chain-rule coefficient by a derivative bounded by `M`
costs only the fixed Route-A power factor. -/
theorem paper3FluxExpansionPower_derivative_le_factor_mul
    (p : CM2Params) {uStar x ux M : ℝ} (huStar : 0 < uStar)
    (hx : x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hux : |ux| ≤ M) :
    |p.m * x ^ (p.m - 1) * ux| ≤
      paper3FluxExpansionPowerFactor p uStar * M := by
  rw [abs_mul]
  exact mul_le_mul
    (paper3FluxExpansionPower_derivativeCoeff_le_factor p huStar hx) hux
    (abs_nonneg _) (paper3FluxExpansionPowerFactor_nonneg p uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The physical power itself stays under the fixed Route-A ceiling. -/
theorem paper3FluxExpansionPower_abs_le_ceiling
    (p : CM2Params) {uStar x : ℝ} (huStar : 0 < uStar)
    (hx : x ∈ Set.Icc (uStar / 2) (3 * uStar / 2)) :
    |x ^ p.m| ≤ paper3FluxExpansionPowerCeiling p uStar := by
  have hxpos : 0 < x := (by linarith [huStar, hx.1])
  have hR0 : 0 ≤ 3 * uStar / 2 := by positivity
  rw [abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
  unfold paper3FluxExpansionPowerCeiling
  have hmono : x ^ p.m ≤ (3 * uStar / 2) ^ p.m :=
    Real.rpow_le_rpow hxpos.le hx.2 p.hm.le
  linarith [Real.rpow_nonneg hR0 p.m]
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Real
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem abs_seven_sum_le
    (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  calc
    |a + b + c + d + e + f + g| ≤ |a + b + c + d + e + f| + |g| :=
      abs_add_le _ _
    _ ≤ (|a + b + c + d + e| + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|a + b + c + d| + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (((|a + b + c| + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((((|a + b| + |c|) + |d|) + |e|) + |f|) + |g| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
      have hab := abs_add_le a b
      linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Route-(a) pointwise majorant.  Only the bounded factors are absorbed into
the quadratic constant; `z1xx`, `z2xx`, and `zxx` are left as `L²` factors. -/
theorem paper3EliminatedFluxRemainderDerivativeValue_fluxExpansion
    (H : EliminatedFluxDerivativeExpansionBounds)
    {uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx : ℝ}
    (hw : |w| ≤ H.M) (hwx : |wx| ≤ H.M)
    (hu : |uStar + w| ≤ H.U)
    (hz1x : |z1x| ≤ H.Cz1x * H.L)
    (hz2x : |z2x| ≤ H.Cz2x * H.M * H.L)
    (hqDiff : |qDiff| ≤ H.Cq * H.L)
    (hqx : |qx| ≤ H.Cqx * H.L)
    (hzx : |zx| ≤ H.Czx * H.L) :
    |paper3EliminatedFluxRemainderDerivativeValue
        uStar qStar w wx z1x z1xx z2x z2xx qDiff qx zx zxx| ≤
      eliminatedFluxDerivativeExpansionConstant H qStar * H.M * H.L +
        |qStar| * H.M * |z1xx| +
        H.U * |qStar| * |z2xx| +
        H.U * H.Cq * H.L * |zxx| := by
  have hM0 := H.M_nonneg
  have hL0 := H.L_nonneg
  have hU0 := H.U_nonneg
  have hz1c0 := H.Cz1x_nonneg
  have hz2c0 := H.Cz2x_nonneg
  have hq0 := H.Cq_nonneg
  have hqx0 := H.Cqx_nonneg
  have hzx0 := H.Czx_nonneg
  have hL1 : H.L ≤ 1 := H.L_le_M.trans H.M_le_one
  have hMM : H.M * H.M ≤ H.M := by
    calc
      H.M * H.M ≤ H.M * 1 :=
        mul_le_mul_of_nonneg_left H.M_le_one H.M_nonneg
      _ = H.M := mul_one _
  have hLL : H.L * H.L ≤ H.M * H.L :=
    mul_le_mul_of_nonneg_right H.L_le_M H.L_nonneg
  have hMLL : H.M * H.L * H.L ≤ H.M * H.L := by
    nlinarith [mul_nonneg H.M_nonneg H.L_nonneg]
  have h1 : |wx * qStar * z1x| ≤
      (|qStar| * H.Cz1x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz1x * H.L) := by gcongr
      _ = _ := by ring
  have h2 : |w * qStar * z1xx| ≤ |qStar| * H.M * |z1xx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * |z1xx| := by gcongr
      _ = _ := by ring
  have h3 : |wx * qStar * z2x| ≤
      (|qStar| * H.Cz2x) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * |qStar| * (H.Cz2x * H.M * H.L) := by gcongr
      _ = (|qStar| * H.Cz2x) * (H.M * H.M) * H.L := by ring
      _ ≤ (|qStar| * H.Cz2x) * H.M * H.L := by
        gcongr
  have h4 : |(uStar + w) * qStar * z2xx| ≤
      H.U * |qStar| * |z2xx| := by
    rw [abs_mul, abs_mul]
    gcongr
  have h5 : |wx * qDiff * zx| ≤
      (H.Cq * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.M * (H.Cq * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.Cq * H.Czx) * (H.M * H.L * H.L) := by ring
      _ ≤ (H.Cq * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hMLL
          (mul_nonneg H.Cq_nonneg H.Czx_nonneg)
      _ = _ := by ring
  have h6 : |(uStar + w) * qx * zx| ≤
      (H.U * H.Cqx * H.Czx) * H.M * H.L := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cqx * H.L) * (H.Czx * H.L) := by gcongr
      _ = (H.U * H.Cqx * H.Czx) * (H.L * H.L) := by ring
      _ ≤ (H.U * H.Cqx * H.Czx) * (H.M * H.L) :=
        mul_le_mul_of_nonneg_left hLL
          (mul_nonneg (mul_nonneg H.U_nonneg H.Cqx_nonneg) H.Czx_nonneg)
      _ = _ := by ring
  have h7 : |(uStar + w) * qDiff * zxx| ≤
      H.U * H.Cq * H.L * |zxx| := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ H.U * (H.Cq * H.L) * |zxx| := by gcongr
      _ = _ := by ring
  unfold paper3EliminatedFluxRemainderDerivativeValue
  have hsum := abs_seven_sum_le
    (wx * qStar * z1x) (w * qStar * z1xx)
    (wx * qStar * z2x) ((uStar + w) * qStar * z2xx)
    (wx * qDiff * zx) ((uStar + w) * qx * zx)
    ((uStar + w) * qDiff * zxx)
  unfold eliminatedFluxDerivativeExpansionConstant
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.HeatKernelGradientEstimates
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
lemma paper3ResolvedSourceValue_series_summable
    (p : CM2Params) {a : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (x : ℝ) :
    Summable fun k : ℕ =>
      a k * intervalNeumannResolverWeight p k *
        unitIntervalCosineMode k x := by
  let m : ℕ → ℝ := fun k =>
    intervalNeumannResolverWeight p k * unitIntervalCosineMode k x
  have hm : Summable fun k => (m k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      (intervalNeumannResolverWeight_sq_summable p)
    intro k
    have hcos : (unitIntervalCosineMode k x) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_cos_le_one _
    dsimp [m]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hcos
  have hprod : Summable fun k : ℕ => a k * m k := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
      ((ha.add hm).mul_left (1 / 2))
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a k), sq_abs (m k),
      sq_nonneg (|a k| - |m k|)]
  convert hprod using 1
  funext k
  dsimp [m]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ResolvedSourceValue_add
    (p : CM2Params) {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2)
    (hb : Summable fun k => (b k) ^ 2) (x : ℝ) :
    paper3ResolvedSourceValue p (fun k => a k + b k) x =
      paper3ResolvedSourceValue p a x + paper3ResolvedSourceValue p b x := by
  unfold paper3ResolvedSourceValue
  rw [← (paper3ResolvedSourceValue_series_summable p ha x).tsum_add
    (paper3ResolvedSourceValue_series_summable p hb x)]
  refine tsum_congr (fun k => ?_)
  ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Real
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3SensitivityDerivativeValue_abs_le
    {beta v vx : ℝ} (hbeta : 0 ≤ beta) (hv : 0 ≤ v) :
    |paper3SensitivityDerivativeValue beta v vx| ≤ beta * |vx| := by
  have hbase : (1 : ℝ) ≤ 1 + v := by linarith
  have hexp : -beta - 1 ≤ 0 := by linarith
  have hpowle : (1 + v) ^ (-beta - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
  have hpow0 : 0 ≤ (1 + v) ^ (-beta - 1) :=
    Real.rpow_nonneg (by linarith) _
  unfold paper3SensitivityDerivativeValue
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hbeta, abs_of_nonneg hpow0]
  have hbetaPow : beta * (1 + v) ^ (-beta - 1) ≤ beta := by
    simpa using mul_le_mul_of_nonneg_left hpowle hbeta
  exact mul_le_mul_of_nonneg_right hbetaPow (abs_nonneg _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3SensitivityFactor_sub_abs_le
    {beta v₁ v₂ : ℝ} (hbeta : 0 ≤ beta)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    |paper3SensitivityFactor beta v₁ - paper3SensitivityFactor beta v₂| ≤
      beta * |v₁ - v₂| := by
  simpa [paper3SensitivityFactor] using
    Chemotaxis.IntervalChemFluxLipschitz.oneAddRpow_neg_lipschitz
      hbeta hv₁ hv₂
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Real
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact value-series decomposition of the elliptic signal perturbation. -/
theorem paper3IntervalResolver_value_sub_eq_signalComponents
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1)
    (hsource_u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2)
    (hsource_star : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2)
    (hsource_lin : Summable fun k : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar u k) ^ 2)
    (hsource_rem : Summable fun k : ℕ =>
      (paper3QuadraticEllipticSourceCoeffReal p uStar u k) ^ 2)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x -
        intervalNeumannResolverR p (fun _ => uStar) x =
      paper3LinearSignalValue p uStar u x.1 +
        paper3QuadraticSignalValue p uStar u x.1 := by
  rw [resolverR_apply_eq, resolverR_apply_eq]
  have hsub :=
    (resolver_cosineSeries_summable_of_sourceL2 p hsource_u x.1).tsum_sub
      (resolver_cosineSeries_summable_of_sourceL2 p hsource_star x.1)
  simp only [unitIntervalCosineMode] at hsub
  rw [← hsub]
  simp only [paper3LinearSignalValue, paper3QuadraticSignalValue]
  rw [← paper3ResolvedSourceValue_add p hsource_lin hsource_rem x.1]
  unfold paper3ResolvedSourceValue
  refine tsum_congr (fun k => ?_)
  have hsplit := intervalNeumannResolverCoeff_split
    p uStar u k hlin hrem
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  rw [hre, paper3IntervalEllipticLinearResolvedCoeff_re_eq,
    paper3IntervalEllipticRemainderResolvedCoeff_re_eq]
  simp only [unitIntervalCosineMode]
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann resolver of the constant density `uStar` is the constant
`nu*uStar^gamma/mu`. -/
theorem intervalNeumannResolverR_const
    (p : CM2Params) (uStar : ℝ) (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x =
      p.ν * uStar ^ p.γ / p.μ := by
  rw [resolverR_apply_eq]
  have hterm : ∀ k : ℕ,
      (intervalNeumannResolverCoeff p (fun _ => uStar) k).re *
          Real.cos ((k : ℝ) * Real.pi * x.1) =
        cosineCoeffs (fun _ : ℝ => p.ν * uStar ^ p.γ) k *
          unitIntervalCosineMode k x.1 /
            (p.μ + unitIntervalCosineEigenvalue k) := by
    intro k
    rw [resolverCoeff_re_eq,
      intervalNeumannResolverSourceCoeff_const_re]
    simp only [unitIntervalCosineMode, unitIntervalCosineEigenvalue,
      unitIntervalNeumannSpectrum]
    ring
  rw [tsum_congr hterm]
  exact const_reconstruction p (p.ν * uStar ^ p.γ) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium elliptic relation identifies the constant resolver with
the prescribed chemical equilibrium. -/
theorem intervalNeumannResolverR_const_eq_vStar
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => uStar) x = vStar := by
  rw [intervalNeumannResolverR_const]
  rw [div_eq_iff p.hμ.ne']
  simpa [mul_comm] using heq.elliptic_relation.symm
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The physical chemical perturbation of an `intervalDomainM` solution is
the exact sum of the resolved linear signal and nonlinear source correction. -/
theorem solution_lift_v_sub_eq_signalComponents_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift (v t) x - vStar =
      paper3LinearSignalValue p uStar (u t) x +
        paper3QuadraticSignalValue p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hv := solution_v_eq_resolver_pointwiseM hsol ht hx
  have hsplit := paper3IntervalResolver_value_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverR_const_eq_vStar p heq xp
  dsimp [xp] at hv hsplit hconst
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On the closed interval, the chemical gradient of an `intervalDomainM`
solution is the exact sum of the resolved linear and nonlinear gradients. -/
theorem solution_lift_v_deriv_eq_signalGradientComponents_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x =
      paper3LinearSignalGradient p uStar (u t) x +
        paper3QuadraticSignalGradient p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, hx⟩
  have hvgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hx
  rw [resolverGradReal_eq p (u t) xp] at hvgrad
  have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverRGrad_const p uStar xp
  dsimp [xp] at hvgrad hsplit hconst
  linarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Along a faithful `intervalDomainM` classical solution, the exact
three-term expansion uses the resolved physical gradient split. -/
theorem solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t) x =
      (((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m) *
          paper3SensitivityFactor p.β vStar *
            paper3LinearSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          paper3SensitivityFactor p.β vStar *
            paper3QuadraticSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar) *
          deriv (intervalDomainLift (v t)) x) := by
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x := by
    simpa [intervalDomainLift, hx] using
      (hsol.v_nonneg (t := t)
        (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
  rw [paper3ChemFluxRemainderProfileM_eq_eliminated
    p uStar vStar (u t) (v t) hx hv_nonneg]
  apply paper3EliminatedFluxRemainder_eq
  exact solution_lift_v_deriv_eq_signalGradientComponents_generalM
    hsol ht heq Hsplit hx
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel
open scoped Topology
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On an interior positive-time slice of a faithful `intervalDomainM`
solution, the physical chemotaxis flux remainder has the exact seven-term
Route-A derivative.  The first derivative factor is the chain-rule value
`m u^(m-1) u_x`; strict positivity of the classical slice handles arbitrary
positive real `m` without a spurious `m = 1` restriction. -/
theorem solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
  let wpow : ℝ → ℝ := fun y =>
    (intervalDomainLift (u t) y) ^ p.m - uStar ^ p.m
  let z1x : ℝ → ℝ := paper3LinearSignalGradient p uStar (u t)
  let z2x : ℝ → ℝ := paper3QuadraticSignalGradient p uStar (u t)
  let q : ℝ → ℝ := fun y =>
    paper3SensitivityFactor p.β (intervalDomainLift (v t) y)
  let zx : ℝ → ℝ := fun y => z1x y + z2x y
  let three : ℝ → ℝ :=
    paper3EliminatedFluxRemainderThreeTermProfile (uStar ^ p.m)
      (paper3SensitivityFactor p.β vStar) wpow z1x z2x q zx
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).2
  have huDiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hvDiff : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hu_pos : 0 < intervalDomainLift (u t) x := by
    simpa [intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
      hsol.u_pos_prime
        (x := (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint))
        ht.1 ht.2
  have hpow : HasDerivAt
      (fun y => (intervalDomainLift (u t) y) ^ p.m)
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    exact (Real.hasDerivAt_rpow_const
      (x := intervalDomainLift (u t) x) (p := p.m)
      (Or.inl hu_pos.ne')).comp x huDiff.hasDerivAt
  have hwpow : HasDerivAt wpow
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    simpa [wpow] using hpow.sub_const (uStar ^ p.m)
  have hz1 := paper3LinearSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hlin hx
  have hz2 := paper3QuadraticSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hquad hx
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x :=
    lift_v_nonneg_Icc hsol ht.1 ht.2 x (Set.Ioo_subset_Icc_self hx)
  have hq := paper3SensitivityFactor_comp_hasDerivAt
    (beta := p.β) hvDiff.hasDerivAt (by linarith)
      (rfl : intervalDomainLift (v t) x = intervalDomainLift (v t) x)
  have hthree : HasDerivAt three
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
    apply paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
      hwpow hz1 hz2 hq (hz1.add hz2)
    all_goals rfl
  have heqOn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) y =
        three y := by
    intro y hy
    have hphys := solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    dsimp [three, paper3EliminatedFluxRemainderThreeTermProfile,
      wpow, z1x, z2x, q, zx]
    rw [hphys, hgrad]
    ring
  have hevent :
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) =ᶠ[𝓝 x]
        three := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro y hy
    exact heqOn y hy
  exact hthree.congr_of_eventuallyEq hevent
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T t uStar vStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (C : ℝ) (hC : 0 < C)
    (hsignal : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3LinearSignalValue p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M ∧
      |paper3LinearSignalLaplacian p uStar (u t) x| ≤ C * M ∧
      |paper3QuadraticSignalValue p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M ^ 2 ∧
      |paper3QuadraticSignalLaplacian p uStar (u t) x| ≤ C * M ^ 2)
    (hM0 : 0 ≤ M)
    (hscaledM1 : paper3FluxExpansionPowerFactor p uStar * M ≤ 1)
    (hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2))
    (hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M)
    (hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M) :
    ∃ H : EliminatedFluxDerivativeExpansionL2Data,
      H.bounds.M = paper3FluxExpansionPowerFactor p uStar * M ∧
        H.bounds.L = M ∧
        H.profile = deriv (paper3ChemFluxRemainderProfileM
          p uStar vStar (u t) (v t)) ∧
        H.z1xx = paper3LinearSignalLaplacian p uStar (u t) ∧
        H.l2Constant =
          paper3FluxExpansionL2ConstantGeneralM p uStar vStar C := by
  let P : ℝ := paper3FluxExpansionPowerFactor p uStar
  let U : ℝ := paper3FluxExpansionPowerCeiling p uStar
  let B : EliminatedFluxDerivativeExpansionBounds :=
    { M := P * M
      L := M
      U := U
      Cz1x := C
      Cz2x := C
      Cq := 2 * p.β * C
      Cqx := 2 * p.β * C
      Czx := 2 * C
      M_nonneg := mul_nonneg (paper3FluxExpansionPowerFactor_nonneg p uStar) hM0
      M_le_one := by simpa [P] using hscaledM1
      L_nonneg := hM0
      L_le_M := by
        have hP := paper3FluxExpansionPowerFactor_one_le p uStar
        dsimp [P]
        nlinarith [mul_nonneg (sub_nonneg.mpr hP) hM0]
      U_nonneg := (paper3FluxExpansionPowerCeiling_pos p heq.u_pos).le
      Cz1x_nonneg := hC.le
      Cz2x_nonneg := hC.le
      Cq_nonneg := mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
      Cqx_nonneg := mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
      Czx_nonneg := by positivity }
  let z1xx : ℝ → ℝ := paper3LinearSignalLaplacian p uStar (u t)
  let z2xx : ℝ → ℝ := paper3QuadraticSignalLaplacian p uStar (u t)
  let zxx : ℝ → ℝ := fun x => z1xx x + z2xx x
  let fluxDeriv : ℝ → ℝ :=
    deriv (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
  have hP1 : 1 ≤ P := by
    simpa [P] using paper3FluxExpansionPowerFactor_one_le p uStar
  have hM_le_scaled : M ≤ P * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) hM0]
  have hM1 : M ≤ 1 := hM_le_scaled.trans (by simpa [P] using hscaledM1)
  have hM_sq_le : M ^ 2 ≤ M := by nlinarith
  have hz1xx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |z1xx x| ≤ C * M := by
    intro x hx
    exact (hsignal x hx).2.2.1
  have hz2xx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |z2xx x| ≤ C * M ^ 2 := by
    intro x hx
    exact (hsignal x hx).2.2.2.2.2
  have hzxx_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |zxx x| ≤ (2 * C) * M := by
    intro x hx
    dsimp [zxx]
    calc
      |z1xx x + z2xx x| ≤ |z1xx x| + |z2xx x| := abs_add_le _ _
      _ ≤ C * M + C * M ^ 2 :=
        add_le_add (hz1xx_bound x hx) (hz2xx_bound x hx)
      _ ≤ (2 * C) * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hz1xx_mem : MemLp z1xx 2 (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (mul_nonneg hC.le hM0)
    · intro x hx
      exact paper3LinearSignalGradient_hasDerivAt_laplacian
        p uStar (u t) Hlin hx
    · exact hz1xx_bound
  have hz2xx_mem : MemLp z2xx 2 (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (mul_nonneg hC.le (sq_nonneg M))
    · intro x hx
      exact paper3QuadraticSignalGradient_hasDerivAt_laplacian
        p uStar (u t) Hquad hx
    · exact hz2xx_bound
  have hzxx_mem : MemLp zxx 2 (intervalMeasure 1) := by
    exact hz1xx_mem.add hz2xx_mem
  have hz1xx_l2 : intervalL2Size z1xx ≤ C * M :=
    intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg hC.le hM0) hz1xx_mem
      (fun x hx => hz1xx_bound x (Set.Ioo_subset_Icc_self hx))
  have hz2xx_l2_raw : intervalL2Size z2xx ≤ C * M * M := by
    have h := intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg hC.le (sq_nonneg M)) hz2xx_mem
      (fun x hx => hz2xx_bound x (Set.Ioo_subset_Icc_self hx))
    simpa [pow_two, mul_assoc] using h
  have hz2xx_l2 : intervalL2Size z2xx ≤ C * (P * M) * M := by
    calc
      intervalL2Size z2xx ≤ C * M * M := hz2xx_l2_raw
      _ ≤ C * (P * M) * M := by
        nlinarith [mul_nonneg hC.le hM0,
          mul_nonneg (mul_nonneg hC.le hM0) hM0,
          mul_nonneg (sub_nonneg.mpr hP1) (sq_nonneg M)]
  have hzxx_l2 : intervalL2Size zxx ≤ (2 * C) * M :=
    intervalL2Size_le_of_pointwise_abs_bound
      (mul_nonneg (by positivity) hM0) hzxx_mem
      (fun x hx => hzxx_bound x (Set.Ioo_subset_Icc_self hx))
  have hpowDiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |(intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m| ≤ P * M := by
    intro x hx
    simpa [P] using paper3FluxExpansionPower_sub_le_factor_mul p heq.u_pos
      (hu_near x (Set.Ioo_subset_Icc_self hx))
      (hphi_sup x (Set.Ioo_subset_Icc_self hx))
  have hpowDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x| ≤ P * M := by
    intro x hx
    simpa [P] using paper3FluxExpansionPower_derivative_le_factor_mul p heq.u_pos
      (hu_near x (Set.Ioo_subset_Icc_self hx)) (hwx x hx)
  have hpowValue : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |(intervalDomainLift (u t) x) ^ p.m| ≤ U := by
    intro x hx
    simpa [U] using paper3FluxExpansionPower_abs_le_ceiling p heq.u_pos
      (hu_near x (Set.Ioo_subset_Icc_self hx))
  have hz1x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3LinearSignalGradient p uStar (u t) x| ≤ C * M := by
    intro x hx
    exact (hsignal x (Set.Ioo_subset_Icc_self hx)).2.1
  have hz2x_raw : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤ C * M * M := by
    intro x hx
    simpa [pow_two, mul_assoc] using
      (hsignal x (Set.Ioo_subset_Icc_self hx)).2.2.2.2.1
  have hz2x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3QuadraticSignalGradient p uStar (u t) x| ≤
        C * (P * M) * M := by
    intro x hx
    exact (hz2x_raw x hx).trans (by
      nlinarith [mul_nonneg hC.le hM0,
        mul_nonneg (sub_nonneg.mpr hP1) (sq_nonneg M)])
  have hzx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x| ≤
        (2 * C) * M := by
    intro x hx
    calc
      _ ≤ |paper3LinearSignalGradient p uStar (u t) x| +
          |paper3QuadraticSignalGradient p uStar (u t) x| := abs_add_le _ _
      _ ≤ C * M + C * M * M := add_le_add (hz1x x hx) (hz2x_raw x hx)
      _ ≤ (2 * C) * M := by
        nlinarith [mul_nonneg hC.le hM0]
  have hqDiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar| ≤
        (2 * p.β * C) * M := by
    intro x hx
    have hv0 := IntervalDomainM.lift_v_nonneg_Icc
      hsol ht.1 ht.2 x (Set.Ioo_subset_Icc_self hx)
    have hsens := paper3SensitivityFactor_sub_abs_le
      p.hβ hv0 heq.v_nonneg
    have hsplit := solution_lift_v_sub_eq_signalComponents_generalM
      hsol ht heq Hsplit hx
    calc
      _ ≤ p.β * |intervalDomainLift (v t) x - vStar| := hsens
      _ = p.β * |paper3LinearSignalValue p uStar (u t) x +
          paper3QuadraticSignalValue p uStar (u t) x| := by rw [hsplit]
      _ ≤ p.β * (|paper3LinearSignalValue p uStar (u t) x| +
          |paper3QuadraticSignalValue p uStar (u t) x|) := by
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) p.hβ
      _ ≤ p.β * (C * M + C * M ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (hsignal x (Set.Ioo_subset_Icc_self hx)).1
            (hsignal x (Set.Ioo_subset_Icc_self hx)).2.2.2.1) p.hβ
      _ ≤ (2 * p.β * C) * M := by
        nlinarith [mul_nonneg p.hβ hC.le, mul_nonneg hC.le hM0]
  have hqx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x)| ≤
        (2 * p.β * C) * M := by
    intro x hx
    have hv0 := IntervalDomainM.lift_v_nonneg_Icc
      hsol ht.1 ht.2 x (Set.Ioo_subset_Icc_self hx)
    have hsens := paper3SensitivityDerivativeValue_abs_le
      (vx := deriv (intervalDomainLift (v t)) x) p.hβ hv0
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hx)
    calc
      _ ≤ p.β * |deriv (intervalDomainLift (v t)) x| := hsens
      _ = p.β * |paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x| := by rw [hgrad]
      _ ≤ p.β * ((2 * C) * M) :=
        mul_le_mul_of_nonneg_left (hzx x hx) p.hβ
      _ = (2 * p.β * C) * M := by ring
  have hfluxBound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |fluxDeriv x| ≤
        eliminatedFluxDerivativeExpansionConstant B
            (paper3SensitivityFactor p.β vStar) * B.M * B.L +
          |paper3SensitivityFactor p.β vStar| * B.M * |z1xx x| +
          B.U * |paper3SensitivityFactor p.β vStar| * |z2xx x| +
          B.U * B.Cq * B.L * |zxx x| := by
    intro x hx
    have hder := solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
      hsol ht heq Hsplit Hlin Hquad hx
    rw [show fluxDeriv x =
        paper3EliminatedFluxRemainderDerivativeValue
          (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
          ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
          (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
            deriv (intervalDomainLift (u t)) x)
          (paper3LinearSignalGradient p uStar (u t) x) (z1xx x)
          (paper3QuadraticSignalGradient p uStar (u t) x) (z2xx x)
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar)
          (paper3SensitivityDerivativeValue p.β
            (intervalDomainLift (v t) x)
            (deriv (intervalDomainLift (v t)) x))
          (paper3LinearSignalGradient p uStar (u t) x +
            paper3QuadraticSignalGradient p uStar (u t) x)
          (zxx x) by
        simpa [fluxDeriv, z1xx, z2xx, zxx] using hder.deriv]
    apply paper3EliminatedFluxRemainderDerivativeValue_fluxExpansion B
    · exact hpowDiff x hx
    · exact hpowDeriv x hx
    · simpa [B] using hpowValue x hx
    · simpa [B] using hz1x x hx
    · simpa [B] using hz2x x hx
    · simpa [B] using hqDiff x hx
    · simpa [B] using hqx x hx
    · simpa [B] using hzx x hx
  let f0 : ℝ → ℝ := fun _x =>
    eliminatedFluxDerivativeExpansionConstant B
      (paper3SensitivityFactor p.β vStar) * B.M * B.L
  let f1 : ℝ → ℝ := fun x =>
    |paper3SensitivityFactor p.β vStar| * B.M * |z1xx x|
  let f2 : ℝ → ℝ := fun x =>
    B.U * |paper3SensitivityFactor p.β vStar| * |z2xx x|
  let f3 : ℝ → ℝ := fun x => B.U * B.Cq * B.L * |zxx x|
  let majorant : ℝ → ℝ := fun x => ((f0 x + f1 x) + f2 x) + f3 x
  have hmajorant_mem : MemLp majorant 2 (intervalMeasure 1) := by
    have hf0 : MemLp f0 2 (intervalMeasure 1) := memLp_const _
    have hf1 : MemLp f1 2 (intervalMeasure 1) := by
      have hz := hz1xx_mem.abs.const_mul
        (|paper3SensitivityFactor p.β vStar| * B.M)
      simpa [f1] using hz
    have hf2 : MemLp f2 2 (intervalMeasure 1) := by
      have hz := hz2xx_mem.abs.const_mul
        (B.U * |paper3SensitivityFactor p.β vStar|)
      simpa [f2] using hz
    have hf3 : MemLp f3 2 (intervalMeasure 1) := by
      have hz := hzxx_mem.abs.const_mul (B.U * B.Cq * B.L)
      simpa [f3] using hz
    exact ((hf0.add hf1).add hf2).add hf3
  have hmajorant_nonneg : ∀ x, 0 ≤ majorant x := by
    intro x
    dsimp [majorant, f0, f1, f2, f3]
    have hK := eliminatedFluxDerivativeExpansionConstant_nonneg B
      (paper3SensitivityFactor p.β vStar)
    have h0 : 0 ≤ eliminatedFluxDerivativeExpansionConstant B
        (paper3SensitivityFactor p.β vStar) * B.M * B.L :=
      mul_nonneg (mul_nonneg hK B.M_nonneg) B.L_nonneg
    have h1 : 0 ≤ |paper3SensitivityFactor p.β vStar| * B.M *
        |z1xx x| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) B.M_nonneg) (abs_nonneg _)
    have h2 : 0 ≤ B.U * |paper3SensitivityFactor p.β vStar| *
        |z2xx x| :=
      mul_nonneg (mul_nonneg B.U_nonneg (abs_nonneg _)) (abs_nonneg _)
    have h3 : 0 ≤ B.U * B.Cq * B.L * |zxx x| :=
      mul_nonneg (mul_nonneg (mul_nonneg B.U_nonneg B.Cq_nonneg)
        B.L_nonneg) (abs_nonneg _)
    exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3
  have hflux_mem : MemLp fluxDeriv 2 (intervalMeasure 1) := by
    apply memLp_two_of_pointwise_mul_Ioo (B := 1) (by norm_num)
      (measurable_deriv _).aestronglyMeasurable hmajorant_mem
    intro x hx
    rw [one_mul, abs_of_nonneg (hmajorant_nonneg x)]
    exact hfluxBound x hx
  let Hflux : EliminatedFluxDerivativeExpansionL2Data :=
    { bounds := B
      qStar := paper3SensitivityFactor p.β vStar
      Cz1xx := C
      Cz2xx := C
      Czxx := 2 * C
      profile := fluxDeriv
      z1xx := z1xx
      z2xx := z2xx
      zxx := zxx
      Cz1xx_nonneg := hC.le
      Cz2xx_nonneg := hC.le
      Czxx_nonneg := by positivity
      profile_memLp := hflux_mem
      z1xx_memLp := hz1xx_mem
      z2xx_memLp := hz2xx_mem
      zxx_memLp := hzxx_mem
      profile_bound := hfluxBound
      z1xx_l2 := by simpa [B] using hz1xx_l2
      z2xx_l2 := by simpa [B] using hz2xx_l2
      zxx_l2 := by simpa [B] using hzxx_l2 }
  refine ⟨Hflux, rfl, rfl, rfl, rfl, ?_⟩
  simp only [Hflux, EliminatedFluxDerivativeExpansionL2Data.l2Constant, B,
    eliminatedFluxDerivativeExpansionConstant,
    paper3FluxExpansionL2ConstantGeneralM, U]
