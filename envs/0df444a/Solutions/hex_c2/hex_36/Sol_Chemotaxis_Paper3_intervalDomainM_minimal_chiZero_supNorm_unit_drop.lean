-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_minimal_chiZero_supNorm_unit_drop
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:33:29.367997+00:00
-- url     : https://prove2.me/submissions/deb528dc-c074-4a00-ab78-14197646e33d

import Definitions.hex_bf.hex_e0.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivCtheta
import Definitions.hex_be.hex_5e.Def_Chemotaxis_PDE_Interval_IntervalSemigroupC1ApproxIdentity
import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
import Definitions.hex_40.hex_53.Def_Chemotaxis_Paper3_IntervalDomainUniformHeatKernelFloor
import Mathlib
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On `1 <= t <= 2` and `|z| <= 1`, the Gaussian is bounded below by the
fixed positive constant `unitWindowHeatKernelFloor`. -/
theorem unitWindowHeatKernelFloor_le_heatKernel
    {t z : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) (hz : z ∈ Icc (-1 : ℝ) 1) :
    unitWindowHeatKernelFloor ≤ heatKernel t z := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have hden_floor_pos : 0 < Real.sqrt (8 * Real.pi) := by positivity
  have hzsq : z ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith [hz.2])
      (show 0 ≤ 1 + z by linarith [hz.1])]
  have harg : -(1 : ℝ) / 4 ≤ -z ^ 2 / (4 * t) := by
    have h4t : 0 < 4 * t := by positivity
    rw [le_div_iff₀ h4t]
    nlinarith [hzsq, ht.1]
  have hexp : Real.exp (-(1 : ℝ) / 4) ≤ Real.exp (-z ^ 2 / (4 * t)) :=
    Real.exp_le_exp.mpr harg
  have hrad : 4 * Real.pi * t ≤ 8 * Real.pi := by
    nlinarith [ht.2, hpi]
  have hsqrt : Real.sqrt (4 * Real.pi * t) ≤ Real.sqrt (8 * Real.pi) :=
    Real.sqrt_le_sqrt hrad
  have hinv : 1 / Real.sqrt (8 * Real.pi) ≤
      1 / Real.sqrt (4 * Real.pi * t) := by
    exact one_div_le_one_div_of_le hden_pos hsqrt
  unfold unitWindowHeatKernelFloor heatKernel
  exact mul_le_mul hinv hexp (Real.exp_pos _).le
    (le_of_lt (div_pos zero_lt_one hden_pos))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The full Neumann heat kernel has the same uniform floor on the compact
unit positive-time window. -/
theorem unitWindowHeatKernelFloor_le_intervalNeumannFullKernel
    {t x y : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    unitWindowHeatKernelFloor ≤ intervalNeumannFullKernel t x y := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hxy : x - y ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hfloor := unitWindowHeatKernelFloor_le_heatKernel ht hxy
  rw [intervalNeumannFullKernel]
  have hsumA := latticeGaussianSummable ht0 (x - y)
  have hsumB := latticeGaussianSummable ht0 (x + y)
  have hsum : Summable (fun k : ℤ =>
      heatKernel t (x - y + 2 * (k : ℝ)) +
        heatKernel t (x + y + 2 * (k : ℝ))) := hsumA.add hsumB
  have hterm :
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
          heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) ≤
        ∑' k : ℤ,
          (heatKernel t (x - y + 2 * (k : ℝ)) +
            heatKernel t (x + y + 2 * (k : ℝ))) := by
    simpa using hsum.sum_le_tsum ({(0 : ℤ)} : Finset ℤ)
      (fun k _ => add_nonneg (heatKernel_nonneg ht0 _)
        (heatKernel_nonneg ht0 _))
  have hdirect : heatKernel t (x - y) ≤
      heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
        heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) := by
    norm_num
    exact heatKernel_nonneg ht0 _
  exact hfloor.trans (hdirect.trans hterm)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Quantitative positivity improvement of the full Neumann semigroup on the
unit positive-time window.  A nonnegative source is bounded below after heat
propagation by the kernel floor times its total mass. -/
theorem unitWindowHeatKernelFloor_mul_integral_le_semigroup
    {t x : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) (hx : x ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} {B : ℝ}
    (hf_int : Integrable f (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hf_nonneg : ∀ y, y ∈ Icc (0 : ℝ) 1 → 0 ≤ f y)
    (hf_bound : ∀ y, |f y| ≤ B) :
    unitWindowHeatKernelFloor *
        (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) ≤
      intervalFullSemigroupOperator t f x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hK_int := intervalNeumannFullKernel_integrable ht0 x
  have hKf_int : Integrable
      (fun y => intervalNeumannFullKernel t x y * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    have hmul : Integrable
        (fun y => f y * intervalNeumannFullKernel t x y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
      hK_int.bdd_mul hf_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact (hf_bound y).trans (le_abs_self B))
    exact hmul.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hfloor_f_int : Integrable (fun y => unitWindowHeatKernelFloor * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    hf_int.const_mul unitWindowHeatKernelFloor
  calc
    unitWindowHeatKernelFloor *
          (∫ y, f y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1)) =
        ∫ y, unitWindowHeatKernelFloor * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
            rw [integral_const_mul]
    _ ≤ ∫ y, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
      apply integral_mono_ae hfloor_f_int hKf_int
      simp only [Chemotaxis.IntervalDomain.intervalMeasure,
        Chemotaxis.IntervalDomain.intervalSet]
      refine (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_le_mul_of_nonneg_right
        (unitWindowHeatKernelFloor_le_intervalNeumannFullKernel ht hx hy)
        (hf_nonneg y hy)
    _ = intervalFullSemigroupOperator t f x := rfl
end Chemotaxis.Paper3
end
end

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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainNegativeMassConvergenceMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control bounds the concrete interval supremum norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_abs_le
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    intervalDomain.supNorm f ≤ K := by
  unfold intervalDomain intervalDomainSupNorm
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hne : (Set.range fun x : intervalDomainPoint => |f x|).Nonempty :=
    ⟨|f x₀|, Set.mem_range_self x₀⟩
  exact csSup_le hne (by
    rintro _ ⟨x, rfl⟩
    exact h x)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control by the supremum norm for a faithful slice. -/
theorem abs_lift_le_supNorm_M
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hc : Continuous (u τ) := by
    have := hcont.comp_continuous (continuous_subtype_val)
      (fun x : intervalDomainPoint => x.2)
    exact this.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have himg := isCompact_univ.image hc.abs
    rw [Set.image_univ] at himg
    exact himg.bddAbove
  change |intervalDomainLift (u τ) y| ≤ sSup _
  rw [intervalDomainLift, dif_pos hy]
  exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs intervalNeumannFullKernel
  intervalNeumannFullKernel_integrable intervalFullSemigroupOperator_const)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive-time restart with χ₀ = 0 and a = b = 0,
the solution equals the heat semigroup applied to the initial slice.
This holds for all `m` because the `m`-dependent chemotaxis flux is
multiplied by χ₀ = 0 and the logistic source vanishes. -/
 theorem intervalDomainM_minimal_chiZero_restart_heat
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ = 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {a : ℝ} (ha0 : 0 < a) (x : intervalDomainPoint) :
    u (a + 1) x =
      intervalFullSemigroupOperator 1 (intervalDomainLift (u a)) x.1 := by
  have hH : 0 < a + 2 := by linarith
  have hsol := huv.classical (a + 2) hH
  have hr := IntervalDomainM.intervalDomainM_classical_bform_restart_pointwise
    hsol ha0 (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
      (by norm_num : (0 : ℝ) < 1) (le_rfl : (1 : ℝ) ≤ 1) x
  have hlogzero : ∀ w : intervalDomainPoint → ℝ,
      logisticLifted p w = fun _ => 0 := by
    intro w
    funext y
    unfold logisticLifted
    unfold intervalLogisticSource
    rw [ha, hb]
    simp [intervalDomainLift]
  have hintzero :
      (∫ s in (0 : ℝ)..1,
        intervalFullSemigroupOperator (1 - s)
          (logisticLifted p
            (IntervalDomainM.classicalRestartTrajectoryM a 1 u s)) x.1) = 0 := by
    have hfun : (fun s : ℝ =>
        intervalFullSemigroupOperator (1 - s)
          (logisticLifted p
            (IntervalDomainM.classicalRestartTrajectoryM a 1 u s)) x.1) =
        fun _ => 0 := by
      funext s
      rw [hlogzero]
      unfold intervalFullSemigroupOperator
      simp
    rw [hfun]
    simp
  rw [intervalConjugateDuhamelMapM, hχ, hintzero] at hr
  simpa using hr
end
end Chemotaxis.Paper3
end

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs intervalNeumannFullKernel
  intervalNeumannFullKernel_integrable intervalFullSemigroupOperator_const)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ = 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {a uStar d : ℝ} (ha0 : 0 < a)
    (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hgap : uStar + d ≤ intervalDomainM.supNorm (u a)) :
    intervalDomainM.supNorm (u (a + 1)) ≤
      intervalDomainM.supNorm (u a) - unitWindowHeatKernelFloor * d := by
  let M : ℝ := intervalDomainM.supNorm (u a)
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith) hgap
  have hH : 0 < a + 2 := by linarith
  have hsol := huv.classical (a + 2) hH
  have hat : a ∈ Ioo (0 : ℝ) (a + 2) := ⟨ha0, by linarith⟩
  let U : ℝ → ℝ := liftRepr (u a)
  have hU_cont : Continuous U := by
    apply liftRepr_continuous
    exact ((hsol.regularity.2.2.2.2.1 a hat).1.1).continuousOn
  have hU_eq : ∀ y ∈ Icc (0 : ℝ) 1,
      U y = intervalDomainLift (u a) y := by
    intro y hy
    exact liftRepr_eq_on_Icc hy
  have hU_nonneg : ∀ y, 0 ≤ U y := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact (hsol.u_pos_prime hat.1 hat.2).le
  have hU_le : ∀ y, U y ≤ M := by
    intro y
    dsimp [U, liftRepr]
    exact le_trans (le_abs_self _) (abs_lift_le_supNorm_M hsol hat
      (clamp01_mem y))
  have hU_mass : (∫ y in (0 : ℝ)..1, U y) = uStar := by
    calc ∫ y in (0 : ℝ)..1, U y
        = ∫ y in (0 : ℝ)..1, intervalDomainLift (u a) y := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
          exact hU_eq y hy
      _ = intervalDomainM.integral (u a) := rfl
      _ = uStar := by simpa [intervalDomainM] using hmass a ha0
  have hU_abs : ∀ y, |U y| ≤ M := by
    intro y
    rw [abs_of_nonneg (hU_nonneg y)]
    exact hU_le y
  let f : ℝ → ℝ := fun y => M - U y
  have hf_cont : Continuous f := continuous_const.sub hU_cont
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => sub_nonneg.mpr (hU_le y)
  have hf_bound : ∀ y, |f y| ≤ M := by
    intro y
    rw [abs_of_nonneg (hf_nonneg y)]
    dsimp [f]
    linarith [hU_nonneg y]
  have hU_int : Integrable U (intervalMeasure 1) :=
    intervalMeasure_integrable_of_abs_bound
      hU_cont.aestronglyMeasurable hU_abs
  have hf_int : Integrable f (intervalMeasure 1) :=
    (integrable_const M).sub hU_int
  have hUint : (∫ y, U y ∂(intervalMeasure 1)) = uStar := by
    rw [IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    calc
      (∫ y in (0 : ℝ)..1, U y) =
          ∫ y in (0 : ℝ)..1, intervalDomainLift (u a) y := by
            apply intervalIntegral.integral_congr
            intro y hy
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            exact hU_eq y hy
      _ = intervalDomainM.integral (u a) := rfl
      _ = uStar := by simpa [intervalDomainM] using hmass a ha0
  have hf_mass : (∫ y, f y ∂(intervalMeasure 1)) = M - uStar := by
    dsimp [f]
    rw [integral_sub (integrable_const M) hU_int,
      intervalMeasure_integral_const (L := (1 : ℝ)) (c := M) (by norm_num),
      hUint]
    ring
  have hpoint : ∀ x : intervalDomainPoint,
      u (a + 1) x ≤ M - unitWindowHeatKernelFloor * d := by
    intro x
    have hfloor := unitWindowHeatKernelFloor_mul_integral_le_semigroup
      (t := (1 : ℝ)) (x := x.1)
      ⟨le_rfl, by norm_num⟩ x.2 hf_int hf_cont.aestronglyMeasurable
      (fun y _hy => hf_nonneg y) hf_bound
    rw [hf_mass] at hfloor
    have hK := intervalNeumannFullKernel_integrable
      (by norm_num : (0 : ℝ) < 1) x.1
    have hKM : Integrable
        (fun y => intervalNeumannFullKernel 1 x.1 y * M)
        (intervalMeasure 1) := hK.mul_const M
    have hKU : Integrable
        (fun y => intervalNeumannFullKernel 1 x.1 y * U y)
        (intervalMeasure 1) := by
      have hmul := hK.bdd_mul hU_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact hU_abs y)
      simpa [mul_comm] using hmul
    have hlin :=
      Chemotaxis.IntervalGradDuhamelBound.intervalFullSemigroupOperator_sub
        hKM hKU
    have hSU : intervalFullSemigroupOperator 1 U x.1 = u (a + 1) x := by
      calc
        intervalFullSemigroupOperator 1 U x.1 =
            intervalFullSemigroupOperator 1 (intervalDomainLift (u a)) x.1 :=
          Chemotaxis.IntervalSemigroupC1ApproxIdentity.intervalFullSemigroupOperator_congr_on_Icc
            hU_eq 1 x.1
        _ = u (a + 1) x :=
          (intervalDomainM_minimal_chiZero_restart_heat
            p ha hb hχ huv ha0 x).symm
    have hSf : intervalFullSemigroupOperator 1 f x.1 =
        M - u (a + 1) x := by
      dsimp [f]
      rw [hlin, intervalFullSemigroupOperator_const (by norm_num) M, hSU]
    rw [hSf] at hfloor
    have hgap' : d ≤ M - uStar := by
      dsimp [M]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgap'
      unitWindowHeatKernelFloor_pos.le
    nlinarith
  apply intervalDomain_supNorm_le_of_pointwise_abs_le
  intro x
  exact le_of_eq_of_le
    (abs_of_nonneg ((hsol.u_pos_prime (x := x) (by linarith) (by linarith)).le))
    (hpoint x)
