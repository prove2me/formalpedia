-- Prove2me | solution 1 for Chemotaxis.Paper1.Lemma_2_5_with_explicit_k
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:38:42.101495+00:00
-- url     : https://prove2.me/submissions/19a36328-f94c-4a8a-8ca1-4b9eb46d216c

import Definitions.hex_5b.hex_f5.Def_Chemotaxis_PDE_Interval_ResolventEstimate
import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.ResolventEstimate
open MeasureTheory Chemotaxis.Paper3
lemma weightedResolventKernelEnvelope_integrable
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    Integrable (fun x : ℝ => Real.exp ((k - c) * |x - y|)) := by
  have hkc_pos : 0 < c - k := by linarith
  have hbase := _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hkc_pos y
  have habs_eq :
      (fun x : ℝ => Real.exp ((k - c) * |x - y|)) =
        (fun x : ℝ => Real.exp (-(c - k) * |y - x|)) := by
    funext x
    rw [abs_sub_comm y x]
    congr 1
    ring
  rw [habs_eq]
  exact hbase
theorem weightedResolventKernelEnvelope_integral_eq
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    (∫ x : ℝ, Real.exp ((k - c) * |x - y|)) =
      wholeLineResolventWeightConstant c k := by
  have hkc_pos : 0 < c - k := by linarith
  have hbase := _root_.Chemotaxis.Paper1.integral_exp_neg_mul_abs_sub hkc_pos y
  have habs_eq :
      (fun x : ℝ => Real.exp ((k - c) * |x - y|)) =
        (fun x : ℝ => Real.exp (-(c - k) * |y - x|)) := by
    funext x
    rw [abs_sub_comm y x]
    congr 1
    ring
  rw [habs_eq]
  simpa [wholeLineResolventWeightConstant] using hbase
end Chemotaxis.PDE.ResolventEstimate
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem ExponentialWeight.differentiableAt_weight
    (psi : ExponentialWeight) (x : ℝ) :
    DifferentiableAt ℝ psi.weight x :=
  (psi.smooth.differentiable two_ne_zero).differentiableAt
theorem ExponentialWeight.hasDerivAt_log_weight
    (psi : ExponentialWeight) (x : ℝ) :
    HasDerivAt (fun z => Real.log (psi.weight z))
      (deriv psi.weight x / psi.weight x) x :=
  (psi.differentiableAt_weight x).hasDerivAt.log (ne_of_gt (psi.pos x))
theorem ExponentialWeight.deriv_log_weight_eq
    (psi : ExponentialWeight) (x : ℝ) :
    deriv (fun z => Real.log (psi.weight z)) x =
      deriv psi.weight x / psi.weight x :=
  (psi.hasDerivAt_log_weight x).deriv
theorem ExponentialWeight.deriv_log_weight_abs_le
    (psi : ExponentialWeight) {k : ℝ} (hk : 0 ≤ k)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    (x : ℝ) :
    |deriv (fun z => Real.log (psi.weight z)) x| ≤ k := by
  rw [psi.deriv_log_weight_eq x, abs_div, abs_of_pos (psi.pos x)]
  exact div_le_of_le_mul₀ (psi.pos x).le hk (hk_bound x)
theorem ExponentialWeight.weight_ratio_le
    (psi : ExponentialWeight) {k : ℝ} (hk : 0 ≤ k)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    (x y : ℝ) :
    psi.weight x ≤ psi.weight y * Real.exp (k * |x - y|) := by
  have hlog_diff : Differentiable ℝ (fun z => Real.log (psi.weight z)) :=
    (psi.smooth.differentiable two_ne_zero).log (fun z => ne_of_gt (psi.pos z))
  have hlog_bound : ∀ z, ‖deriv (fun w => Real.log (psi.weight w)) z‖ ≤ k := by
    intro z
    rw [Real.norm_eq_abs]
    exact psi.deriv_log_weight_abs_le hk hk_bound z
  have hmvt : ‖Real.log (psi.weight x) - Real.log (psi.weight y)‖ ≤
      k * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hlog_diff z).hasDerivAt.hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hlog_bound z)
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hx_pos := psi.pos x
  have hy_pos := psi.pos y
  have hlog_sub : Real.log (psi.weight x) - Real.log (psi.weight y) ≤
      k * |x - y| :=
    le_trans (le_abs_self _) hmvt
  rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hy_pos)] at hlog_sub
  have hdiv_le := (Real.log_le_iff_le_exp (div_pos hx_pos hy_pos)).mp hlog_sub
  rw [div_le_iff₀ hy_pos] at hdiv_le
  linarith
theorem Psi_deriv_abs_rpow_le_Psi_rpow
    {u : ℝ → ℝ} {l mu pExp : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 0 < pExp)
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y) (x : ℝ) :
    |deriv (fun z => Psi u l mu z) x| ^ pExp ≤
      (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp := by
  have hbound := Psi_deriv_abs_le_general hl hmu hu hu_nonneg x
  have hPsi_nonneg := Psi_nonneg hl hmu hu_nonneg x
  have hsqrt_nonneg : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  calc |deriv (fun z => Psi u l mu z) x| ^ pExp
      ≤ (Real.sqrt l * Psi u l mu x) ^ pExp :=
        Real.rpow_le_rpow (abs_nonneg _) hbound hpExp.le
    _ = (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp :=
        Real.mul_rpow hsqrt_nonneg hPsi_nonneg
theorem kernelConvRpowBound : KernelConvRpowBound := by
  intro K f A pExp hK hf hA hA_pos hpExp hKf hKfp hKint
  -- Lift K to ℝ≥0∞ and build weighted measure μK = K · volume
  let Kd : ℝ → ENNReal := fun y => ENNReal.ofReal (K y)
  let μK := volume.withDensity Kd
  have hKd_aem : AEMeasurable Kd volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      hKint.aestronglyMeasurable.aemeasurable)
  have hKd_ae_lt : ∀ᵐ y ∂volume, Kd y < ⊤ :=
    Eventually.of_forall fun y => ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μK := isFiniteMeasure_withDensity (by
    have : ∫⁻ y, Kd y ∂volume ≤ ENNReal.ofReal (∫ y, K y ∂volume) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun y => hK y)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)
  have hμK_mass_e : μK Set.univ = ENNReal.ofReal A := by
    rw [show μK = volume.withDensity Kd from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hKint
        (Eventually.of_forall fun y => hK y), hA]
  have : NeZero μK := ⟨fun h => by
    have : μK Set.univ = 0 := by rw [h]; simp
    rw [hμK_mass_e] at this
    exact absurd (ENNReal.ofReal_eq_zero.mp this) (not_le.mpr hA_pos)⟩
  have hμK_mass : (μK Set.univ).toReal = A := by
    rw [hμK_mass_e, ENNReal.toReal_ofReal hA_pos.le]
  -- Integrable g μK ↔ Integrable ((Kd ·).toReal • g) volume
  have hKd_toReal : ∀ y, (Kd y).toReal = K y := fun y => by
    simp [Kd, ENNReal.toReal_ofReal (hK y)]
  have hf_int_μK : Integrable f μK := by
    rw [show μK = volume.withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀'
        hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • f y) = fun y => K y * f y from
        by ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKf
  have hfp_int_μK : Integrable (fun y => (f y) ^ pExp) μK := by
    rw [show μK = volume.withDensity Kd from rfl,
      integrable_withDensity_iff_integrable_smul₀'
        hKd_aem hKd_ae_lt,
      show (fun y => (Kd y).toReal • (f y) ^ pExp) =
        fun y => K y * (f y) ^ pExp from
        by ext y; simp [hKd_toReal, smul_eq_mul]]
    exact hKfp
  -- ∫ g dμK = ∫ K · g
  have hint_rel : ∀ g : ℝ → ℝ,
      ∫ y, g y ∂μK = ∫ y, K y * g y := fun g => by
    rw [show μK = volume.withDensity Kd from rfl,
      integral_withDensity_eq_integral_toReal_smul₀
        hKd_aem hKd_ae_lt]
    congr 1; ext y; simp [hKd_toReal, smul_eq_mul]
  -- Jensen: (⨍ f ∂μK)^p ≤ ⨍ f^p ∂μK
  have hJ := (convexOn_rpow hpExp).map_average_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ pExp)).continuousOn
    isClosed_Ici
    (Eventually.of_forall fun y => Set.mem_Ici.mpr (hf y))
    hf_int_μK hfp_int_μK
  -- Unpack: (A⁻¹ · ∫Kf)^p ≤ A⁻¹ · ∫Kf^p
  have hμK_real : μK.real Set.univ = A := by
    rw [measureReal_def, hμK_mass]
  simp only [average_eq, hμK_real, smul_eq_mul] at hJ
  rw [hint_rel f, hint_rel (fun y => (f y) ^ pExp)] at hJ
  -- Rearrange to target
  have hA_inv_nn := (inv_pos_of_pos hA_pos).le
  have hIKf_nn : (0 : ℝ) ≤ ∫ y, K y * f y :=
    integral_nonneg (fun y => mul_nonneg (hK y) (hf y))
  rw [Real.mul_rpow hA_inv_nn hIKf_nn] at hJ
  -- hJ : A⁻¹^p * (∫Kf)^p ≤ A⁻¹ * ∫Kf^p
  -- Show A⁻¹ = A⁻¹^p * A^{p-1}, then cancel A⁻¹^p
  have hAip := Real.rpow_pos_of_pos (inv_pos_of_pos hA_pos) pExp
  have hkey : A⁻¹ = A⁻¹ ^ pExp * A ^ (pExp - 1) := by
    rw [Real.inv_rpow hA_pos.le, mul_comm, ← div_eq_mul_inv,
      ← Real.rpow_sub hA_pos,
      show pExp - 1 - pExp = (-1 : ℝ) from by ring, Real.rpow_neg_one]
  conv at hJ => rhs; rw [hkey, mul_assoc]
  exact le_of_mul_le_mul_left hJ hAip
theorem lemma_2_5_jensenStep : Lemma_2_5_JensenStep := by
  intro u l mu pExp hl hmu hpExp hu hu_nn x
  unfold Psi
  set K := fun y => Real.exp (-Real.sqrt l * |x - y|) with hK_def
  have hsqrt := Real.sqrt_pos.mpr hl
  have hK_nn : ∀ y, 0 ≤ K y := fun y => (Real.exp_pos _).le
  have hA_eq : 2 / Real.sqrt l = ∫ y, K y :=
    (integral_exp_neg_mul_abs_sub hsqrt x).symm
  have hA_pos : 0 < 2 / Real.sqrt l := by positivity
  have hK_int : Integrable K :=
    _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hsqrt x
  have hKu_int : Integrable (fun y => K y * u y) :=
    Psi_kernel_integrable_of_isCUnifBdd hl hu x
  have hu_rpow_bdd : IsCUnifBdd (fun y => (u y) ^ pExp) := by
    rcases hu.2 with ⟨M, hM⟩
    exact ⟨hu.1.rpow_const (fun y => Or.inr (by linarith : 0 ≤ pExp)),
      ⟨M ^ pExp, fun y => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hu_nn y) pExp)]
        exact Real.rpow_le_rpow (hu_nn y)
          (by simpa [abs_of_nonneg (hu_nn y)] using hM y)
          (by linarith)⟩⟩
  have hKup_int : Integrable (fun y => K y * (u y) ^ pExp) :=
    Psi_kernel_integrable_of_isCUnifBdd hl hu_rpow_bdd x
  have hJensen := kernelConvRpowBound K u (2 / Real.sqrt l) pExp
    hK_nn hu_nn hA_eq hA_pos hpExp hKu_int hKup_int hK_int
  have hcoeff_pos : 0 < mu / (2 * Real.sqrt l) := by positivity
  rw [Real.mul_rpow hcoeff_pos.le
    (integral_nonneg fun y => mul_nonneg (hK_nn y) (hu_nn y)),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hJensen
    (Real.rpow_nonneg hcoeff_pos.le pExp)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Chemotaxis.PDE.ResolventEstimate
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma integral_exp_combine_eq
    {c k : ℝ} (hk_lt : k < c) (y : ℝ) :
    (∫ x : ℝ, Real.exp ((k - c) * |x - y|)) = 2 / (c - k) := by
  simpa [Chemotaxis.PDE.ResolventEstimate.wholeLineResolventWeightConstant] using
    Chemotaxis.PDE.ResolventEstimate.weightedResolventKernelEnvelope_integral_eq
      hk_lt y
theorem kernel_weight_integral_le_psi
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z) (y : ℝ) :
    ∫ x : ℝ, Real.exp (-c * |x - y|) * psi.weight x ≤
      psi.weight y * (2 / (c - k)) := by
  have _ := hc
  have hpw : ∀ x : ℝ,
      Real.exp (-c * |x - y|) * psi.weight x ≤
        psi.weight y * Real.exp ((k - c) * |x - y|) := by
    intro x
    have hψ_le := psi.weight_ratio_le hk_nn hk_bound x y
    have hexp_nonneg : 0 ≤ Real.exp (-c * |x - y|) := (Real.exp_pos _).le
    have h1 : Real.exp (-c * |x - y|) * psi.weight x ≤
        Real.exp (-c * |x - y|) * (psi.weight y * Real.exp (k * |x - y|)) :=
      mul_le_mul_of_nonneg_left hψ_le hexp_nonneg
    have h_rearrange :
        Real.exp (-c * |x - y|) * (psi.weight y * Real.exp (k * |x - y|)) =
          psi.weight y * Real.exp ((k - c) * |x - y|) := by
      rw [← mul_assoc, mul_comm (Real.exp (-c * |x - y|)) (psi.weight y),
        mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h_rearrange] at h1
    exact h1
  have h_RHS_int : Integrable
      (fun x : ℝ => psi.weight y * Real.exp ((k - c) * |x - y|)) :=
    (weightedResolventKernelEnvelope_integrable hk_lt y).const_mul (psi.weight y)
  have h_LHS_int : Integrable
      (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
    refine h_RHS_int.mono' ?_ ?_
    · have h_meas_left : Measurable (fun x : ℝ => Real.exp (-c * |x - y|)) := by
        fun_prop
      have h_meas_psi : Measurable psi.weight :=
        (psi.smooth.differentiable two_ne_zero).continuous.measurable
      exact (h_meas_left.mul h_meas_psi).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have hpos : 0 ≤ Real.exp (-c * |x - y|) * psi.weight x :=
        mul_nonneg (Real.exp_pos _).le (psi.pos x).le
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact hpw x
  have hint :
      ∫ x, Real.exp (-c * |x - y|) * psi.weight x ≤
        ∫ x, psi.weight y * Real.exp ((k - c) * |x - y|) :=
    MeasureTheory.integral_mono h_LHS_int h_RHS_int hpw
  rw [MeasureTheory.integral_const_mul, integral_exp_combine_eq hk_lt y] at hint
  exact hint
theorem psi_deriv_pExp_weighted_le
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 0 < pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y) :
    ∀ x : ℝ,
      |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
        (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp * psi.weight x := by
  intro x
  have hdrv_le := Psi_deriv_abs_rpow_le_Psi_rpow hl hmu hpExp hu hu_nn x
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  exact mul_le_mul_of_nonneg_right hdrv_le hψ_nn
/-- Pointwise combined estimate: at each x,
`|Ψ'(u)(x)|^p · ψ(x) ≤ √l^p · const_J · ψ(x) · ∫_y K_{x-y} u(y)^p dy`. -/
theorem psi_deriv_pExp_weighted_le_kernel_weighted
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y) :
    ∀ x : ℝ,
      |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
          psi.weight x := by
  intro x
  have hpExp_pos : 0 < pExp := lt_of_lt_of_le zero_lt_one hpExp
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  have hsqrt_nn : 0 ≤ (Real.sqrt l) ^ pExp :=
    Real.rpow_nonneg (Real.sqrt_nonneg l) pExp
  have hPsi_nn : 0 ≤ (Psi u l mu x) ^ pExp :=
    Real.rpow_nonneg (Psi_nonneg hl hmu hu_nn x) pExp
  have h1 := psi_deriv_pExp_weighted_le psi hl hmu hpExp_pos hu hu_nn x
  have h2 : (Psi u l mu x) ^ pExp ≤
      (mu / (2 * Real.sqrt l)) ^ pExp *
          (2 / Real.sqrt l) ^ (pExp - 1) *
          ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp :=
    lemma_2_5_jensenStep u l mu pExp hl hmu hpExp hu hu_nn x
  calc |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x
      ≤ (Real.sqrt l) ^ pExp * (Psi u l mu x) ^ pExp * psi.weight x := h1
    _ ≤ (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp) *
          psi.weight x := by
        have hmul := mul_le_mul_of_nonneg_left h2 hsqrt_nn
        exact mul_le_mul_of_nonneg_right hmul hψ_nn
/-- Integrated combined estimate, given integrability on both sides.  Once
the integrability hypotheses are discharged from Fubini + the
hypothesis `Integrable (u^p · ψ)`, this completes the chain. -/
theorem psi_deriv_pExp_integral_le_kernel_weighted_integral
    (psi : ExponentialWeight) {pExp l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x))
    (hRHS_int :
      Integrable
        (fun x : ℝ =>
          (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
                (2 / Real.sqrt l) ^ (pExp - 1) *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
            psi.weight x)) :
    ∫ x : ℝ, |deriv (fun z => Psi u l mu z) x| ^ pExp * psi.weight x ≤
      ∫ x : ℝ,
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * (u y) ^ pExp)) *
          psi.weight x := by
  refine MeasureTheory.integral_mono hLHS_int hRHS_int ?_
  intro x
  exact psi_deriv_pExp_weighted_le_kernel_weighted psi hl hmu hpExp hu hu_nn x
/-- Conditional Lemma 2.5 with explicit k < √l:  given that the
double-integral form on the right is already known to equal the expected
ψ-weighted form (via Fubini + `kernel_weight_integral_le_psi`), the
combined integral inequality lifts step 2c to its weighted target.
The conditional hypothesis `hFubini_le` packages the Fubini and
weight-transfer reductions in a single inequality so this lemma can be
used while the Fubini bookkeeping is built up. -/
theorem Lemma_2_5_with_explicit_k_via_Fubini_hypothesis
    (psi : ExponentialWeight) {pExp gamma l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    {u : ℝ → ℝ} (hu : IsCUnifBdd (fun y => (u y) ^ gamma))
    (hu_nn : ∀ y, 0 ≤ (u y) ^ gamma)
    (hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x))
    (hRHS_int :
      Integrable
        (fun x : ℝ =>
          (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
                (2 / Real.sqrt l) ^ (pExp - 1) *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x))
    {C : ℝ}
    (hFubini_le :
      (∫ x : ℝ,
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x) ≤
        C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x) :
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
  have hstep3 :=
    psi_deriv_pExp_integral_le_kernel_weighted_integral
      (psi := psi) (pExp := pExp) (l := l) (mu := mu)
      hl hmu hpExp hu hu_nn hLHS_int hRHS_int
  exact le_trans hstep3 hFubini_le
/-- An `ExponentialWeight` ψ is integrable on `ℝ` (Lebesgue measure): the
`decay` field gives `ψ(x) ≤ exp(-k|x|)` for some `k > 0`, and the
exponential bound is integrable. -/
theorem ExponentialWeight.integrable (psi : ExponentialWeight) :
    Integrable psi.weight := by
  obtain ⟨k, hk_pos, hψ_le⟩ := psi.decay
  have h_meas : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_exp_int : Integrable (fun x : ℝ => Real.exp (-k * |x|)) := by
    have : (fun x : ℝ => Real.exp (-k * |x|)) =
        (fun x : ℝ => Real.exp (-k * |0 - x|)) := by
      funext x; rw [zero_sub, abs_neg]
    rw [this]
    exact _root_.Chemotaxis.Paper1.kernel_exp_neg_mul_abs_integrable hk_pos 0
  refine h_exp_int.mono' h_meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (psi.pos x).le]
  exact hψ_le x
/-- For each `y ∈ ℝ`, the function `x ↦ ψ(x) · exp(-c|x-y|)` is
integrable on `ℝ` (dominated by `ψ` × bounded factor `exp ≤ 1`). -/
theorem ExponentialWeight.kernel_integrable
    (psi : ExponentialWeight) {c : ℝ} (_hc : 0 < c) (y : ℝ) :
    Integrable (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) := by
  have hψ_int : Integrable psi.weight := psi.integrable
  have h_meas_psi : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_meas_exp : Measurable (fun x : ℝ => Real.exp (-c * |x - y|)) := by
    fun_prop
  refine hψ_int.mono' (h_meas_psi.mul h_meas_exp).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
  have hexp_nn : 0 ≤ Real.exp (-c * |x - y|) := (Real.exp_pos _).le
  have hexp_le_one : Real.exp (-c * |x - y|) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have habs_nn : 0 ≤ |x - y| := abs_nonneg _
    have hc_nn : 0 ≤ c := _hc.le
    nlinarith
  have hLHS_nn : 0 ≤ psi.weight x * Real.exp (-c * |x - y|) :=
    mul_nonneg hψ_nn hexp_nn
  rw [Real.norm_eq_abs, abs_of_nonneg hLHS_nn]
  have h1 := mul_le_mul_of_nonneg_left hexp_le_one hψ_nn
  linarith
/-- The joint function `(x, y) ↦ ψ(x) · exp(-c|x-y|) · v(y)` is integrable
on `volume.prod volume`, provided `ψ` has log-derivative bounded by `k < c`
and `ψ · v` is integrable.  Proven via `integrable_prod_iff'` with
domination by `kernel_weight_integral_le_psi`. -/
theorem joint_kernel_weight_v_integrable
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    Integrable
      (Function.uncurry
        (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y))
      (MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume) := by
  have h_meas_psi : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_meas_uncurry :
      Measurable
        (Function.uncurry
          (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)) := by
    unfold Function.uncurry
    have hf : Measurable (fun p : ℝ × ℝ => psi.weight p.1) :=
      h_meas_psi.comp measurable_fst
    have hg : Measurable (fun p : ℝ × ℝ => Real.exp (-c * |p.1 - p.2|)) := by
      fun_prop
    have hh : Measurable (fun p : ℝ × ℝ => v p.2) :=
      hv_meas.comp measurable_snd
    exact (hf.mul hg).mul hh
  refine (MeasureTheory.integrable_prod_iff' h_meas_uncurry.aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · -- ∀ᵐ y, Integrable (fun x => f(x, y))
    refine Filter.Eventually.of_forall fun y => ?_
    -- f(x, y) = ψ(x) · exp(-c|x-y|) · v(y) = (ψ(x) · exp(-c|x-y|)) · v(y)
    have h_eq :
        (fun x : ℝ =>
          Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y)) =
          (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
      funext x
      unfold Function.uncurry
      ring
    rw [h_eq]
    exact (psi.kernel_integrable hc y).const_mul (v y)
  · -- Integrable (fun y => ∫ x, ‖f(x, y)‖)
    -- Bound by v(y) · ψ(y) · 2/(c-k)
    have h_bound : ∀ y, ∫ x, ‖Function.uncurry
        (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y) (x, y)‖ ≤
          v y * (psi.weight y * (2 / (c - k))) := by
      intro y
      have h_nonneg : ∀ x : ℝ,
          0 ≤ Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y) := by
        intro x
        unfold Function.uncurry
        exact mul_nonneg (mul_nonneg (psi.pos x).le (Real.exp_pos _).le) (hv_nn y)
      have h_norm_eq :
          (fun x : ℝ => ‖Function.uncurry
            (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
            (x, y)‖) =
            (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
        funext x
        rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg x)]
        unfold Function.uncurry
        ring
      rw [h_norm_eq]
      rw [MeasureTheory.integral_const_mul]
      have h_kw_raw :=
        kernel_weight_integral_le_psi psi hc hk_nn hk_lt hk_bound y
      -- h_kw_raw integrand is `exp(-c|x-y|) * ψ(x)`; flip to `ψ(x) * exp(-c|x-y|)`
      have h_kw :
          ∫ x : ℝ, psi.weight x * Real.exp (-c * |x - y|) ≤
            psi.weight y * (2 / (c - k)) := by
        have h_eq :
            (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) =
              (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
          funext x; ring
        rw [h_eq]
        exact h_kw_raw
      exact mul_le_mul_of_nonneg_left h_kw (hv_nn y)
    -- Now show Integrable (fun y => ∫ x, ‖...‖)
    set g : ℝ → ℝ := fun y => 2 / (c - k) * (psi.weight y * v y) with hg_def
    have hg_int : Integrable g := hv_int.const_mul (2 / (c - k))
    refine MeasureTheory.Integrable.mono' hg_int ?_ ?_
    · -- AEStronglyMeasurable of (fun y => ∫ x, ‖...‖ ∂volume)
      have h_unc_norm_strong : StronglyMeasurable
          (Function.uncurry
            (fun x y : ℝ => ‖psi.weight x * Real.exp (-c * |x - y|) * v y‖)) :=
        h_meas_uncurry.norm.stronglyMeasurable
      exact (MeasureTheory.StronglyMeasurable.integral_prod_left
        h_unc_norm_strong).aestronglyMeasurable
    · -- ∀ᵐ y, ‖∫ x, ‖f‖‖ ≤ g y
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs]
      have h_int_nn : 0 ≤ ∫ x, ‖Function.uncurry
          (fun x y : ℝ => psi.weight x * Real.exp (-c * |x - y|) * v y)
          (x, y)‖ :=
        MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
      rw [abs_of_nonneg h_int_nn]
      have h_g_eq : g y = v y * (psi.weight y * (2 / (c - k))) := by
        change 2 / (c - k) * (psi.weight y * v y) =
          v y * (psi.weight y * (2 / (c - k)))
        ring
      rw [h_g_eq]
      exact h_bound y
/-- The Fubini + weight-transfer step:
`∫_x ψ(x) · (∫_y K_{x-y} · v(y) dy) dx ≤ ψ(y)-weighted ∫ v · 2/(c-k)`.
Joint integrability comes from `joint_kernel_weight_v_integrable`;
the inner ∫ y bound comes from `kernel_weight_integral_le_psi`. -/
theorem kernel_v_psi_double_integral_le
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    (∫ x : ℝ, psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) ≤
      2 / (c - k) * ∫ y : ℝ, psi.weight y * v y := by
  set f : ℝ → ℝ → ℝ :=
    fun x y => psi.weight x * Real.exp (-c * |x - y|) * v y
  have hjoint :=
    joint_kernel_weight_v_integrable psi hc hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  -- LHS: ψ(x) · ∫_y K(x,y) · v(y) dy = ∫_y f(x,y) dy
  have hLHS_eq :
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) =
        (fun x : ℝ => ∫ y : ℝ, f x y) := by
    funext x
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    change psi.weight x * (Real.exp (-c * |x - y|) * v y) =
      psi.weight x * Real.exp (-c * |x - y|) * v y
    ring
  rw [hLHS_eq]
  -- Apply Fubini swap
  rw [MeasureTheory.integral_integral_swap hjoint]
  -- Now: ∫_y ∫_x f(x,y) dx dy ≤ ∫_y ψ(y) · v(y) · 2/(c-k) dy
  -- Inner: ∫_x f(x,y) = ∫_x ψ(x) K(x,y) v(y) dx = v(y) · ∫_x ψ(x) K(x,y) dx ≤ v(y) · ψ(y) · 2/(c-k)
  have h_inner_bound : ∀ y : ℝ,
      ∫ x : ℝ, f x y ≤ v y * (psi.weight y * (2 / (c - k))) := by
    intro y
    have h_eq :
        (fun x : ℝ => f x y) =
          (fun x : ℝ => v y * (psi.weight x * Real.exp (-c * |x - y|))) := by
      funext x
      change psi.weight x * Real.exp (-c * |x - y|) * v y =
        v y * (psi.weight x * Real.exp (-c * |x - y|))
      ring
    rw [h_eq, MeasureTheory.integral_const_mul]
    have h_kw_raw :=
      kernel_weight_integral_le_psi psi hc hk_nn hk_lt hk_bound y
    have h_kw :
        ∫ x : ℝ, psi.weight x * Real.exp (-c * |x - y|) ≤
          psi.weight y * (2 / (c - k)) := by
      have h_flip :
          (fun x : ℝ => psi.weight x * Real.exp (-c * |x - y|)) =
            (fun x : ℝ => Real.exp (-c * |x - y|) * psi.weight x) := by
        funext x; ring
      rw [h_flip]
      exact h_kw_raw
    exact mul_le_mul_of_nonneg_left h_kw (hv_nn y)
  have hint_LHS : Integrable (fun y : ℝ => ∫ x : ℝ, f x y) :=
    hjoint.integral_prod_right
  have hint_RHS : Integrable
      (fun y : ℝ => v y * (psi.weight y * (2 / (c - k)))) := by
    have : (fun y : ℝ => v y * (psi.weight y * (2 / (c - k)))) =
        (fun y : ℝ => (2 / (c - k)) * (psi.weight y * v y)) := by
      funext y; ring
    rw [this]
    exact hv_int.const_mul _
  have hbound :
      ∫ y : ℝ, ∫ x : ℝ, f x y ≤
        ∫ y : ℝ, v y * (psi.weight y * (2 / (c - k))) :=
    MeasureTheory.integral_mono hint_LHS hint_RHS h_inner_bound
  -- Simplify RHS to 2/(c-k) · ∫ψv
  have hRHS_eq :
      ∫ y : ℝ, v y * (psi.weight y * (2 / (c - k))) =
        2 / (c - k) * ∫ y : ℝ, psi.weight y * v y := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y; ring
  rw [hRHS_eq] at hbound
  exact hbound
/-- The RHS function `(√l)^p · C_J · (∫_y K v) · ψ(x)` is integrable in x.
Reduces via `Integrable.integral_prod_left` on the joint integrability
from `joint_kernel_weight_v_integrable`. -/
theorem psi_kernel_v_integral_integrable
    (psi : ExponentialWeight) {c k : ℝ} (hc : 0 < c) (hk_nn : 0 ≤ k)
    (hk_lt : k < c)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {v : ℝ → ℝ} (hv_nn : ∀ y, 0 ≤ v y) (hv_meas : Measurable v)
    (hv_int : Integrable (fun y : ℝ => psi.weight y * v y)) :
    Integrable
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) := by
  set f : ℝ → ℝ → ℝ :=
    fun x y => psi.weight x * Real.exp (-c * |x - y|) * v y
  have hjoint :=
    joint_kernel_weight_v_integrable psi hc hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  -- Show the function in x equals (fun x => ∫ y, f x y)
  have h_eq :
      (fun x : ℝ => psi.weight x *
        (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) =
        (fun x : ℝ => ∫ y : ℝ, f x y) := by
    funext x
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    change psi.weight x * (Real.exp (-c * |x - y|) * v y) =
      psi.weight x * Real.exp (-c * |x - y|) * v y
    ring
  rw [h_eq]
  exact hjoint.integral_prod_left
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Chemotaxis.PDE.ResolventEstimate
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    (psi : ExponentialWeight) {pExp gamma l mu k : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    (hgamma : 0 < gamma) (hk_nn : 0 ≤ k)
    (hk_lt : k < Real.sqrt l)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hint_hyp :
      Integrable
        (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x)) :
    Integrable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x) ∧
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      ((Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k)))) *
        ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
  set c : ℝ := Real.sqrt l with hc_def
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hl
  have hpExp_pos : 0 < pExp := lt_of_lt_of_le zero_lt_one hpExp
  have hu_gamma_nn : ∀ y, 0 ≤ (u y) ^ gamma := fun y =>
    Real.rpow_nonneg (hu_nn y) gamma
  have hu_gamma_bdd : IsCUnifBdd (fun y => (u y) ^ gamma) := by
    rcases hu.2 with ⟨M, hM⟩
    exact ⟨hu.1.rpow_const (fun y => Or.inr hgamma.le),
      ⟨M ^ gamma, fun y => by
        rw [abs_of_nonneg (hu_gamma_nn y)]
        have hM_nn : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hM 0)
        exact Real.rpow_le_rpow (hu_nn y)
          (by simpa [abs_of_nonneg (hu_nn y)] using hM y) hgamma.le⟩⟩
  set v : ℝ → ℝ := fun y => ((u y) ^ gamma) ^ pExp with hv_def
  have hv_nn : ∀ y, 0 ≤ v y := fun y => Real.rpow_nonneg (hu_gamma_nn y) pExp
  have h_u_gamma_cont : Continuous (fun y => (u y) ^ gamma) :=
    hu.1.rpow_const (fun y => Or.inr hgamma.le)
  have h_v_cont : Continuous v := by
    rw [hv_def]
    exact h_u_gamma_cont.rpow_const (fun y => Or.inr hpExp_pos.le)
  have hv_meas : Measurable v := h_v_cont.measurable
  have hv_int :
      Integrable (fun y : ℝ => psi.weight y * v y) := by
    have h_eq : (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) =
        (fun y : ℝ => psi.weight y * v y) := by
      funext y
      show ((u y) ^ gamma) ^ pExp * psi.weight y = psi.weight y * v y
      rw [hv_def]; ring
    rw [h_eq] at hint_hyp
    exact hint_hyp
  have hRHS_int_bare :
      Integrable
        (fun x : ℝ => psi.weight x *
          (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) :=
    psi_kernel_v_integral_integrable psi hc_pos hk_nn hk_lt hk_bound hv_nn hv_meas hv_int
  set Cinner : ℝ :=
    (mu / (2 * Real.sqrt l)) ^ pExp *
      (2 / Real.sqrt l) ^ (pExp - 1) with hCinner_def
  set Couter : ℝ := (Real.sqrt l) ^ pExp with hCouter_def
  have hRHS_int_full :
      Integrable
        (fun x : ℝ =>
          Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x) := by
    have h_eq :
        (fun x : ℝ =>
            Couter *
              (Cinner *
                (∫ y : ℝ,
                  Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
              psi.weight x) =
          (fun x : ℝ =>
            (Couter * Cinner) *
              (psi.weight x *
                (∫ y : ℝ,
                  Real.exp (-c * |x - y|) * v y))) := by
      funext x
      show Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x =
          (Couter * Cinner) *
            (psi.weight x *
              (∫ y : ℝ,
                Real.exp (-c * |x - y|) * v y))
      rw [hc_def, hv_def]
      ring
    rw [h_eq]
    exact hRHS_int_bare.const_mul (Couter * Cinner)
  have h_deriv_meas :
      Measurable (deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z)) :=
    measurable_deriv _
  have h_psi_meas : Measurable psi.weight :=
    (psi.smooth.differentiable two_ne_zero).continuous.measurable
  have h_abs_meas : Measurable
      (fun x : ℝ => |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x|) := by
    have := h_deriv_meas.norm
    simpa [Real.norm_eq_abs] using this
  have h_abs_pow_meas : Measurable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp) :=
    h_abs_meas.pow_const pExp
  have hLHS_meas :
      Measurable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x) :=
    h_abs_pow_meas.mul h_psi_meas
  have hLHS_int :
      Integrable
        (fun x : ℝ =>
          |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x) := by
    refine hRHS_int_full.mono' hLHS_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hbd := psi_deriv_pExp_weighted_le_kernel_weighted psi (u := fun y => (u y)^gamma)
      hl hmu hpExp hu_gamma_bdd hu_gamma_nn x
    have hψ_nn : 0 ≤ psi.weight x := (psi.pos x).le
    have h_LHS_nn :
        0 ≤ |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
            psi.weight x :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) pExp) hψ_nn
    rw [Real.norm_eq_abs, abs_of_nonneg h_LHS_nn]
    change |deriv _ x| ^ pExp * psi.weight x ≤
        Couter *
          (Cinner *
            (∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x
    rw [hCouter_def, hCinner_def]
    exact hbd
  have hFub := kernel_v_psi_double_integral_le psi hc_pos hk_nn hk_lt hk_bound
    hv_nn hv_meas hv_int
  set C : ℝ := Couter * Cinner * (2 / (c - k)) with hC_def
  have hCinner_nn : 0 ≤ Cinner := by
    rw [hCinner_def]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)
  have hCouter_nn : 0 ≤ Couter := by
    rw [hCouter_def]
    exact Real.rpow_nonneg (Real.sqrt_nonneg l) _
  have hC_outer_inner_nn : 0 ≤ Couter * Cinner := mul_nonneg hCouter_nn hCinner_nn
  have hFub_scaled :
      (Couter * Cinner) *
        (∫ x : ℝ, psi.weight x *
          (∫ y : ℝ, Real.exp (-c * |x - y|) * v y)) ≤
      C * ∫ y : ℝ, psi.weight y * v y := by
    rw [hC_def]
    have := mul_le_mul_of_nonneg_left hFub hC_outer_inner_nn
    linarith
  have hRHS_int_eq :
      ∫ x : ℝ,
          Couter *
            (Cinner *
              (∫ y : ℝ,
                Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
            psi.weight x =
        (Couter * Cinner) *
          ∫ x : ℝ, psi.weight x *
            (∫ y : ℝ, Real.exp (-c * |x - y|) * v y) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext x
    rw [hc_def, hv_def]
    ring
  have hFub_le :
      (∫ x : ℝ,
        Couter *
          (Cinner *
            (∫ y : ℝ,
              Real.exp (-Real.sqrt l * |x - y|) * ((u y) ^ gamma) ^ pExp)) *
          psi.weight x) ≤
      C * ∫ y : ℝ, psi.weight y * v y := by
    rw [hRHS_int_eq]
    exact hFub_scaled
  have h_target_RHS_eq :
      C * ∫ y : ℝ, psi.weight y * v y =
        C * ∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x := by
    congr 1
    rw [hv_def]
    have h_eq :
        (fun y : ℝ => psi.weight y * ((u y) ^ gamma) ^ pExp) =
          (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) := by
      funext y; ring
    rw [h_eq]
  rw [h_target_RHS_eq] at hFub_le
  have hassemble :=
    Lemma_2_5_with_explicit_k_via_Fubini_hypothesis (psi := psi)
      (pExp := pExp) (gamma := gamma) (l := l) (mu := mu) (C := C)
      hl hmu hpExp hu_gamma_bdd hu_gamma_nn hLHS_int hRHS_int_full hFub_le
  have hC_full_eq :
      C =
        (Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k))) := by
    rw [hC_def, hCouter_def, hCinner_def, hc_def]
    ring
  rw [hC_full_eq] at hassemble
  exact ⟨hLHS_int, hassemble⟩
