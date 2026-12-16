-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_weightedMovingHeatFullGeneratorCandidate_uniform_sqrt_holder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:38:57.917213+00:00
-- url     : https://prove2.me/submissions/70044fab-8f06-4387-b738-bee429f5640c

import Definitions.hex_d4.hex_7b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
import Mathlib
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_0b.hex_ca.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatL2Semigroup_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatL2Semigroup eta c t =
      weightedMovingHeatL2CLM eta c t ht := by
  simp only [weightedMovingHeatL2Semigroup, dif_pos ht]
theorem WholeLineL2SchurKernelData.toCLM_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) : ‖hK.toCLM‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hK.mass_nonneg hK.toL2Fun_norm_le
theorem weightedMovingHeatGeneratorMass_le_bound
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatGeneratorMass eta c t ≤
      weightedMovingHeatGeneratorMassBound eta c t := by
  let H2 : ℝ → ℝ := fun z =>
    |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z|
  let H1 : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  let H0 : ℝ → ℝ := fun z => heatKernel t z
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGrowth eta c t *
      (H2 z + |c - 2 * eta| * H1 z +
        |eta ^ 2 - c * eta| * H0 z)
  have hGint : Integrable G volume := by
    have h2 :=
      Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
    have h1 := heatKernel_deriv_abs_integrable ht
    have h0 := heatKernel_integrable ht
    dsimp only [G, H2, H1, H0]
    exact ((h2.add (h1.const_mul |c - 2 * eta|)).add
      (h0.const_mul |eta ^ 2 - c * eta|)).const_mul
        (weightedMovingHeatGrowth eta c t)
  have hbaseInt := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have hpoint : ∀ z,
      |weightedMovingHeatGeneratorBase eta c t z| ≤ G z := by
    intro z
    have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
    have hk : 0 ≤ heatKernel t z := heatKernel_nonneg ht z
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hg]
    dsimp only [G, H2, H1, H0]
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
          (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
          (eta ^ 2 - c * eta) * heatKernel t z| ≤
          |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |(c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z| +
            |(eta ^ 2 - c * eta) * heatKernel t z| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |c - 2 * eta| * |deriv (fun w : ℝ => heatKernel t w) z| +
            |eta ^ 2 - c * eta| * heatKernel t z := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have hmono : weightedMovingHeatGeneratorMass eta c t ≤ ∫ z : ℝ, G z := by
    unfold weightedMovingHeatGeneratorMass
    exact integral_mono hbaseInt hGint hpoint
  have h2int : Integrable H2 volume :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
  have h1int : Integrable H1 volume := heatKernel_deriv_abs_integrable ht
  have h0int : Integrable H0 volume := heatKernel_integrable ht
  have hG_eval :
      (∫ z : ℝ, G z) = weightedMovingHeatGrowth eta c t *
        ((∫ z : ℝ, H2 z) +
          |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
          |eta ^ 2 - c * eta|) := by
    have hadd12 :
        (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) =
          (∫ z : ℝ, H2 z) +
            ∫ z : ℝ, |c - 2 * eta| * H1 z :=
      integral_add h2int (h1int.const_mul |c - 2 * eta|)
    have hadd120 :
        (∫ z : ℝ,
            (H2 z + |c - 2 * eta| * H1 z) +
              |eta ^ 2 - c * eta| * H0 z) =
          (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) +
            ∫ z : ℝ, |eta ^ 2 - c * eta| * H0 z :=
      integral_add (h2int.add (h1int.const_mul |c - 2 * eta|))
        (h0int.const_mul |eta ^ 2 - c * eta|)
    dsimp only [G]
    rw [integral_const_mul]
    rw [hadd120, hadd12]
    rw [integral_const_mul, integral_const_mul,
      heatKernel_deriv_abs_integral ht,
      heatKernel_integral_eq_one ht, mul_one]
  rw [hG_eval] at hmono
  unfold weightedMovingHeatGeneratorMassBound
  refine hmono.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have h2bound :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integral_le ht
  linarith
theorem weightedMovingHeatGeneratorL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatGeneratorL2CLM eta c t ht‖ ≤
      weightedMovingHeatGeneratorMass eta c t :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM_norm_le
/-- On `(0,h]`, the inverse square-root singularity is dominated by the
inverse-time singularity with coefficient `sqrt h`. -/
theorem rpow_neg_half_le_sqrt_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt h * r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hsqrt : Real.sqrt r ≤ Real.sqrt h := Real.sqrt_le_sqrt hrh
  have hinv0 : 0 ≤ r ^ (-(1 : ℝ)) := Real.rpow_nonneg hr0 _
  have hfactor :
      r ^ (-(1 / 2 : ℝ)) =
        Real.sqrt r * r ^ (-(1 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) =
          r ^ ((1 / 2 : ℝ) + (-(1 : ℝ))) := by congr 1; ring
      _ = r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ)) := by
        rw [Real.rpow_add hr]
      _ = Real.sqrt r * r ^ (-(1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsqrt hinv0
/-- On `(0,h]`, a constant is dominated by `h / r`. -/
theorem one_le_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    1 ≤ h * r ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  exact (le_div_iff₀ hr).2 (by simpa using hrh)
theorem weightedMovingHeatGeneratorHorizonConst_nonneg
    {eta c h : ℝ} (hh : 0 ≤ h) :
    0 ≤ weightedMovingHeatGeneratorHorizonConst eta c h := by
  unfold weightedMovingHeatGeneratorHorizonConst
  positivity
/-- The explicit generator mass majorant has the native analytic-semigroup
`r⁻¹` bound on every finite window `(0,h]`. -/
theorem weightedMovingHeatGeneratorMassBound_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    weightedMovingHeatGeneratorMassBound eta c r ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hlambda :
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * h := by
    calc
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |eta ^ 2 - c * eta| * h :=
        mul_le_mul_of_nonneg_left hrh (abs_nonneg _)
  have hgrowth :
      weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * h) := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_le_exp.mpr hlambda
  have hhalf := rpow_neg_half_le_sqrt_mul_rpow_neg_one hr hrh
  have hone := one_le_mul_rpow_neg_one hr hrh
  have hgradCoeff :
      0 ≤ |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) := by
    positivity
  have hzeroCoeff : 0 ≤ |eta ^ 2 - c * eta| := abs_nonneg _
  have hgrad := mul_le_mul_of_nonneg_left hhalf hgradCoeff
  have hgrad' :
      |c - 2 * eta| *
          ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) ≤
        (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
          (Real.sqrt h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_assoc] using hgrad
  have hzero := mul_le_mul_of_nonneg_left hone hzeroCoeff
  have hzero' :
      |eta ^ 2 - c * eta| ≤
        |eta ^ 2 - c * eta| * (h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_one] using hzero
  have hbracket :
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| ≤
        ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by
    calc
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta| ≤
          (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
              (Real.sqrt h * r ^ (-(1 : ℝ))) +
            |eta ^ 2 - c * eta| *
              (h * r ^ (-(1 : ℝ))) := by
        exact add_le_add (add_le_add le_rfl hgrad') hzero'
      _ = ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by ring
  have hraw0 :
      0 ≤ (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| := by
    positivity
  unfold weightedMovingHeatGeneratorMassBound
  rw [two_div_sqrt_four_pi_mul_eq_rpow_cauchy hr]
  calc
    weightedMovingHeatGrowth eta c r *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) ≤
        Real.exp (|eta ^ 2 - c * eta| * h) *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) :=
      mul_le_mul_of_nonneg_right hgrowth hraw0
    _ ≤ Real.exp (|eta ^ 2 - c * eta| * h) *
          (((5 * Real.sqrt 2 / 2) +
              |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
              |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg _)
    _ = weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
      unfold weightedMovingHeatGeneratorHorizonConst
      ring
/-- Native `r⁻¹` operator-norm input for the abstract generator-cancellation
lemma, now discharged by the concrete conjugated Gaussian kernel. -/
theorem weightedMovingHeatGeneratorL2CLM_norm_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    ‖weightedMovingHeatGeneratorL2CLM eta c r hr‖ ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  exact (weightedMovingHeatGeneratorL2CLM_norm_le hr).trans
    ((weightedMovingHeatGeneratorMass_le_bound hr).trans
      (weightedMovingHeatGeneratorMassBound_le_horizon hr hrh))
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Directly packaged `hA` input for
`generator_holder_remainder_pointwise` and its integral corollaries. -/
theorem weightedMovingHeatL2Generator_norm_le_horizon
    (eta c h : ℝ) :
    ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
  intro r hr
  rw [weightedMovingHeatL2Generator_of_pos hr.1]
  exact weightedMovingHeatGeneratorL2CLM_norm_le_horizon hr.1 hr.2
/-- Pointwise positive-time derivative of the full weighted moving heat
kernel. -/
theorem weightedMovingHeatFullKernel_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => weightedMovingHeatFullKernel eta c s z)
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t)) t := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let w : ℝ → ℝ := fun s => z + d * s
  let coeff : ℝ → ℝ := fun s => 1 / Real.sqrt (4 * Real.pi * s)
  let arg : ℝ → ℝ := fun s => -(w s) ^ 2 / (4 * s)
  have hw : HasDerivAt w d t := by
    dsimp [w]
    refine ((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    refine ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hlin0 : 4 * Real.pi * t ≠ 0 := by positivity
  have hsqrt := hlin.sqrt hlin0
  have hsqrt0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hcoeff0 := (hasDerivAt_const t (1 : ℝ)).div hsqrt hsqrt0
  have hcoeff : HasDerivAt coeff
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    dsimp [coeff]
    refine hcoeff0.congr_deriv ?_
    have hsquare : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
      Real.sq_sqrt (by positivity)
    have hsquare' : Real.sqrt (t * 4 * Real.pi) ^ 2 = 4 * Real.pi * t := by
      rw [show t * 4 * Real.pi = 4 * Real.pi * t by ring]
      exact hsquare
    rw [hsquare]
    field_simp
    ring
  have hnum := (hw.pow 2).neg
  have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    refine ((hasDerivAt_id t).const_mul 4).congr_deriv ?_
    ring
  have ht4 : 4 * t ≠ 0 := by positivity
  have harg0 := hnum.div hden ht4
  have harg : HasDerivAt arg
      ((w t) ^ 2 / (4 * t ^ 2) - d * (w t) / (2 * t)) t := by
    dsimp [arg]
    refine harg0.congr_deriv ?_
    dsimp [w]
    norm_num
    field_simp [ne_of_gt ht]
    ring
  have hheat0 := hcoeff.mul harg.exp
  have hheat1 := hheat0.congr_of_eventuallyEq (show
      (fun s => heatKernel s (w s)) =ᶠ[nhds t]
        coeff * fun s => Real.exp (arg s) by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rfl)
  have hheat : HasDerivAt (fun s => heatKernel s (w s))
      (heatKernel t (w t) *
        ((w t) ^ 2 / (4 * t ^ 2) - 1 / (2 * t) - d * (w t) / (2 * t))) t := by
    apply hheat1.congr_deriv
    unfold heatKernel
    dsimp [coeff, arg]
    field_simp [ne_of_gt ht]
    ring
  have hgrowth : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
      (lam * Real.exp (lam * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((hasDerivAt_id t).const_mul lam).exp
  have hprod := hgrowth.mul hheat
  dsimp [weightedMovingHeatFullKernel, weightedMovingHeatGeneratorBase,
    weightedMovingHeatGrowth]
  apply hprod.congr_deriv
  dsimp [lam, d, w] at hprod ⊢
  rw [Chemotaxis.IntervalNeumannFullKernel.deriv_deriv_heatKernel ht]
  rw [deriv_heatKernel ht]
  field_simp [ne_of_gt ht]
  ring
/-- The scalar full-kernel difference quotients converge to the generator in
`L¹(ℝ)`. -/
theorem weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
    {eta c t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun s : ℝ => ∫ z : ℝ,
        |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
          weightedMovingHeatGeneratorBase eta c t
            (z + (c - 2 * eta) * t)|)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
  rcases weightedMovingHeatFullGenerator_local_integrable_bound
      (eta := eta) (c := c) ht with ⟨C, hC, hbaseInt, hgenBound⟩
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
  let base : ℝ → ℝ := fun z =>
    C * Real.exp (-(1 / (24 * t)) * z ^ 2)
  let bound : ℝ → ℝ := fun z => 2 * base z
  let F : ℝ → ℝ → ℝ := fun s z =>
    |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z|
  have htball : t ∈ Metric.ball t (t / 2) :=
    Metric.mem_ball_self (half_pos ht)
  have hFmeas : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hBs : Continuous (weightedMovingHeatFullKernel eta c s) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hBt : Continuous (weightedMovingHeatFullKernel eta c t) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hG : Continuous G := by
      dsimp [G]
      exact (weightedMovingHeatGeneratorBase_continuous
        (eta := eta) (c := c) ht).comp
          (continuous_id.add continuous_const)
    dsimp [F]
    simp only [slope_def_module, smul_eq_mul]
    exact ((continuous_const.mul (hBs.sub hBt)).sub hG).abs.aestronglyMeasurable
  have hboundEventually : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ∀ᵐ z ∂volume, ‖F s z‖ ≤ bound z := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t (half_pos ht)),
      self_mem_nhdsWithin] with s hs hsne
    have hst : s ≠ t := by simpa using hsne
    filter_upwards with z
    have hderiv : ∀ q ∈ Metric.ball t (t / 2),
        HasDerivWithinAt
          (fun a => weightedMovingHeatFullKernel eta c a z)
          (weightedMovingHeatGeneratorBase eta c q
            (z + (c - 2 * eta) * q))
          (Metric.ball t (t / 2)) q := by
      intro q hq
      have hdist := Metric.mem_ball.mp hq
      rw [Real.dist_eq] at hdist
      have hqpos : 0 < q := by linarith [(abs_lt.mp hdist).1]
      exact (weightedMovingHeatFullKernel_hasDerivAt
        (eta := eta) (c := c) hqpos z).hasDerivWithinAt
    have hmvt := (convex_ball t (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => weightedMovingHeatFullKernel eta c a z)
      (f' := fun q => weightedMovingHeatGeneratorBase eta c q
        (z + (c - 2 * eta) * q))
      (C := base z) hderiv
      (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hgenBound q hq z)
      htball hs
    have hslope :
        ‖slope (fun q => weightedMovingHeatFullKernel eta c q z) t s‖ ≤
          base z := by
      have hapos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ hapos]
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hGz : |G z| ≤ base z := by
      dsimp [G, base]
      exact hgenBound t htball z
    dsimp [F, bound]
    rw [abs_abs]
    calc
      |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z| ≤
          |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s| +
            |G z| := abs_sub _ _
      _ ≤ base z + base z := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using hslope) hGz
      _ = 2 * base z := by ring
  have hboundInt : Integrable bound volume := by
    dsimp [bound, base]
    exact hbaseInt.const_mul 2
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun s => F s z) (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    filter_upwards with z
    have hslope := (weightedMovingHeatFullKernel_hasDerivAt
      (eta := eta) (c := c) ht z).tendsto_slope
    have hsub := hslope.sub_const
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t))
    have habs := hsub.abs
    simpa only [F, G, sub_self, abs_zero] using habs
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := nhdsWithin t ({t}ᶜ))
    (F := F) (f := fun _ : ℝ => (0 : ℝ))
    bound hFmeas hboundEventually hboundInt hlim
  simpa only [F, G, integral_zero] using hDCT
/-- At every positive time, the totalized weighted moving heat family is
differentiable in operator norm and its derivative is the concrete Gaussian
generator. -/
theorem weightedMovingHeatL2Semigroup_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s)
      (weightedMovingHeatL2Generator eta c t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmass : Tendsto
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    exact (weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
              (eta := eta) (c := c) ht)
  have hupper : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ‖slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t‖ ≤
        weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hsball
    have hdist := Metric.mem_ball.mp hsball
    rw [Real.dist_eq] at hdist
    have hs : 0 < s := by
      linarith [(abs_lt.mp hdist).1]
    let hE := weightedMovingHeatSlopeErrorSchurData eta c t s ht hs
    have hEq :
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
            weightedMovingHeatL2Generator eta c t = hE.toCLM := by
      simp only [slope_def_module]
      rw [weightedMovingHeatL2Semigroup_of_pos hs,
        weightedMovingHeatL2Semigroup_of_pos ht,
        weightedMovingHeatL2Generator_of_pos ht]
      exact (weightedMovingHeatSlopeErrorSchurData_toCLM_eq ht hs).symm
    rw [hEq]
    exact hE.toCLM_norm_le
  have herr : Tendsto
      (fun s : ℝ =>
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      hupper hmass
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (weightedMovingHeatL2Generator eta c t)
/-- Evaluation of the operator-norm derivative gives the positive-time
generator law for every whole-line `L²` datum. -/
theorem weightedMovingHeatL2Semigroup_orbit_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
      (weightedMovingHeatL2Generator eta c t Z) t := by
  simpa using
    (weightedMovingHeatL2Semigroup_hasDerivAt
      (eta := eta) (c := c) ht).clm_apply (hasDerivAt_const t Z)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- On a positive lag interval, the weighted heat orbit is Lipschitz in time
with the expected inverse distance from the zero-lag face. -/
theorem weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    {eta c H r h : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hrhH : r + h ≤ H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c (r + h) Z -
        weightedMovingHeatL2Semigroup eta c r Z‖ ≤
      (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖) * h := by
  have hH : 0 ≤ H := hr.le.trans (le_add_of_nonneg_right hh) |>.trans hrhH
  have hsegPos : ∀ q ∈ Set.Icc r (r + h), 0 < q := by
    intro q hq
    exact hr.trans_le hq.1
  have hderiv : ∀ q ∈ Set.Icc r (r + h),
      HasDerivWithinAt
        (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
        (weightedMovingHeatL2Generator eta c q Z)
        (Set.Icc r (r + h)) q := by
    intro q hq
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) (hsegPos q hq) Z).hasDerivWithinAt
  have hbound : ∀ q ∈ Set.Icc r (r + h),
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ := by
    intro q hq
    have hqH : q ≤ H := hq.2.trans hrhH
    have hop := weightedMovingHeatL2Generator_norm_le_horizon eta c H q
      ⟨hsegPos q hq, hqH⟩
    have hmap : ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
        ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ :=
      ContinuousLinearMap.le_opNorm _ Z
    have hinv : q ^ (-(1 : ℝ)) ≤ r⁻¹ := by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le hr hq.1
    calc
      ‖weightedMovingHeatL2Generator eta c q Z‖ ≤
          ‖weightedMovingHeatL2Generator eta c q‖ * ‖Z‖ := hmap
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H *
            q ^ (-(1 : ℝ))) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right hop (norm_nonneg Z)
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹) *
            ‖Z‖ := by
        gcongr
        exact weightedMovingHeatGeneratorHorizonConst_nonneg hH
      _ = weightedMovingHeatGeneratorHorizonConst eta c H * r⁻¹ * ‖Z‖ :=
        rfl
  have hmvt := (convex_Icc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr (le_add_of_nonneg_right hh))
      (right_mem_Icc.mpr (le_add_of_nonneg_right hh))
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] using hmvt
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)
/-- Uniform operator bound for the totalized weighted heat semigroup on a
compact nonnegative lag window. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    {eta c H lag : ℝ} (hlag : lag ∈ Set.Icc (0 : ℝ) H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : lag = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    have hK : (1 : ℝ) ≤ Real.exp (|eta ^ 2 - c * eta| * H) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonneg (abs_nonneg _) (hlag.1.trans hlag.2)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
  · calc
      ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
          weightedMovingHeatGrowth eta c lag * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right
          (weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc hlag)
          (norm_nonneg Z)
/-- A strongly measurable `L²` forcing history with one uniform norm
budget has an interval-integrable heat history on every finite restart
window.  This is the Hilbert-valued counterpart of the scalar square-budget
producer above. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
    {eta c a r K : ℝ} (har : a ≤ r) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r := by
  have _ := hK
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * K)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  exact (weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    (eta := eta) (c := c) hlag (F q)).trans
      (mul_le_mul_of_nonneg_left (hF q hq) (Real.exp_nonneg _))
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The elementary logarithmic loss generated by the far Duhamel history is
bounded by a square-root modulus. -/
theorem mul_log_div_le_two_sqrt_mul_sqrt
    {H h : ℝ} (hH : 0 < H) (hh : 0 < h) (_hhH : h ≤ H) :
    h * Real.log (H / h) ≤ 2 * Real.sqrt H * Real.sqrt h := by
  have hratio : 0 ≤ H / h := div_nonneg hH.le hh.le
  have hlog := Real.log_le_rpow_div hratio
    (show 0 < (1 / 2 : ℝ) by norm_num)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div hH.le] at hlog
  have hsqrth : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  calc
    h * Real.log (H / h) ≤
        h * ((Real.sqrt H / Real.sqrt h) / (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hh.le
    _ = 2 * Real.sqrt H * Real.sqrt h := by
      field_simp [ne_of_gt hsqrth]
      rw [Real.sq_sqrt hh.le]
/-- Square-root time modulus for an interior exact-weight Duhamel history.
The quantitative constant depends only on the ambient window, the semigroup
parameters, and the uniform forcing norm. -/
theorem weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_sqrt
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (s - q) (F q))
      volume a s) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ ≤
      (3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K +
        2 * weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          Real.sqrt (R - a)) * Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have haR : a < R := by linarith [hst, htR]
  have hfar : a ≤ s - (t - s) := by
    have hhalf : t - s ≤ delta / 2 := hsmall.trans (min_le_left _ _)
    linarith
  have hlog := weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_log
    (eta := eta) (c := c) haR hK has hst htR hstep hfar hF hTint hSint
  have hH : 0 < R - a := sub_pos.mpr haR
  have hsa : 0 < s - a := by linarith
  have hhsa : t - s ≤ s - a := by linarith
  have hlogsqrt0 := mul_log_div_le_two_sqrt_mul_sqrt
    hsa hstep hhsa
  have hsqrtle : Real.sqrt (s - a) ≤ Real.sqrt (R - a) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlogsqrt :
      (t - s) * Real.log ((s - a) / (t - s)) ≤
        2 * Real.sqrt (R - a) * Real.sqrt (t - s) :=
    hlogsqrt0.trans (by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrtle (by norm_num : (0 : ℝ) ≤ 2))
        (Real.sqrt_nonneg _))
  have hstep_one : t - s ≤ 1 := hsmall.trans (min_le_right _ _)
  have hle_sqrt : t - s ≤ Real.sqrt (t - s) := by
    rw [Real.le_sqrt' hstep]
    nlinarith
  have hA0 : 0 ≤ Real.exp (|eta ^ 2 - c * eta| * (R - a)) :=
    Real.exp_nonneg _
  have hCg0 :
      0 ≤ weightedMovingHeatGeneratorHorizonConst eta c (R - a) :=
    weightedMovingHeatGeneratorHorizonConst_nonneg hH.le
  calc
    ‖(∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ ≤
      3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K * (t - s) +
        weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          ((t - s) * Real.log ((s - a) / (t - s))) := by
      simpa only [mul_assoc] using hlog
    _ ≤ 3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K *
          Real.sqrt (t - s) +
        weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          (2 * Real.sqrt (R - a) * Real.sqrt (t - s)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hle_sqrt
          (mul_nonneg (mul_nonneg (by positivity) hA0) hK)
      · exact mul_le_mul_of_nonneg_left hlogsqrt (mul_nonneg hCg0 hK)
    _ = (3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K +
          2 * weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
            Real.sqrt (R - a)) * Real.sqrt (t - s) := by ring
/-- Measurable-history form of the interior square-root estimate.  Both
Bochner interval-integrability premises are generated from the ambient
history measurability and the single uniform forcing bound. -/
theorem weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_sqrt_of_history_measurable
    {eta c a R s t delta K : ℝ}
    (hdelta : 0 < delta) (hK : 0 ≤ K)
    (hsInterior : a + delta ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hstep : 0 < t - s)
    (hsmall : t - s ≤ min (delta / 2) 1)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ r : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a R))) :
    ‖(∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        ∫ q in a..s,
          weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ ≤
      (3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K +
        2 * weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
          Real.sqrt (R - a)) * Real.sqrt (t - s) := by
  have has : a ≤ s := by linarith
  have hat : a ≤ t := has.trans hst
  have hsR : s ≤ R := hst.trans htR
  have hTint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t := by
    apply weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
      hat hK
    · intro q hq
      exact hF q ⟨hq.1, hq.2.trans htR⟩
    · apply (hhist_meas t).mono_measure
      exact Measure.restrict_mono (Set.Icc_subset_Icc_right htR) le_rfl
  have hSint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (s - q) (F q))
      volume a s := by
    apply weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
      has hK
    · intro q hq
      exact hF q ⟨hq.1, hq.2.trans hsR⟩
    · apply (hhist_meas s).mono_measure
      exact Measure.restrict_mono (Set.Icc_subset_Icc_right hsR) le_rfl
  exact weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_sqrt
    hdelta hK hsInterior hst htR hstep hsmall hF hTint hSint
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A local ordered square-root modulus and a uniform norm bound produce one
square-root Hölder constant for every pair in the closed window. -/
theorem exists_uniform_sqrt_holder_of_local_and_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b rho C B : ℝ} {Z : ℝ → E}
    (hrho : 0 < rho) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbound : ∀ q ∈ Set.Icc a b, ‖Z q‖ ≤ B)
    (hlocal : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      s < t → t - s ≤ rho →
        ‖Z t - Z s‖ ≤ C * Real.sqrt (t - s)) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖Z s - Z t‖ ≤ H * Real.sqrt |s - t| := by
  have hsqrtRho : 0 < Real.sqrt rho := Real.sqrt_pos.2 hrho
  let D : ℝ := 2 * B / Real.sqrt rho
  let H : ℝ := C + D
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hH : 0 ≤ H := add_nonneg hC hD
  refine ⟨H, hH, ?_⟩
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hdiff : |s - t| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst.le)]
      ring
    rw [hdiff]
    by_cases hnear : t - s ≤ rho
    · have hraw := hlocal s hs t ht hst hnear
      rw [norm_sub_rev] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (show C ≤ H by dsimp only [H]; linarith [hD])
        (Real.sqrt_nonneg _))
    · have hfar : rho ≤ t - s := le_of_not_ge hnear
      have hsqrt_le : Real.sqrt rho ≤ Real.sqrt (t - s) :=
        Real.sqrt_le_sqrt hfar
      calc
        ‖Z s - Z t‖ ≤ ‖Z s‖ + ‖Z t‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound s hs) (hbound t ht)
        _ = D * Real.sqrt rho := by
          dsimp only [D]
          rw [div_mul_cancel₀ _ hsqrtRho.ne']
          ring
        _ ≤ D * Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_left hsqrt_le hD
        _ ≤ H * Real.sqrt (t - s) :=
          mul_le_mul_of_nonneg_right
            (show D ≤ H by dsimp only [H]; linarith [hC])
            (Real.sqrt_nonneg _)
  · simp only [sub_self, norm_zero, abs_zero, Real.sqrt_zero, mul_zero]
    norm_num
  · have hdiff : |s - t| = s - t := abs_of_pos (sub_pos.mpr hts)
    rw [hdiff]
    by_cases hnear : s - t ≤ rho
    · have hraw := hlocal t ht s hs hts hnear
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (show C ≤ H by dsimp only [H]; linarith [hD])
        (Real.sqrt_nonneg _))
    · have hfar : rho ≤ s - t := le_of_not_ge hnear
      have hsqrt_le : Real.sqrt rho ≤ Real.sqrt (s - t) :=
        Real.sqrt_le_sqrt hfar
      calc
        ‖Z s - Z t‖ ≤ ‖Z s‖ + ‖Z t‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound s hs) (hbound t ht)
        _ = D * Real.sqrt rho := by
          dsimp only [D]
          rw [div_mul_cancel₀ _ hsqrtRho.ne']
          ring
        _ ≤ D * Real.sqrt (s - t) :=
          mul_le_mul_of_nonneg_left hsqrt_le hD
        _ ≤ H * Real.sqrt (s - t) :=
          mul_le_mul_of_nonneg_right
            (show D ≤ H by dsimp only [H]; linarith [hC])
            (Real.sqrt_nonneg _)
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c a L R K B : ℝ}
    (haL : a < L) (hLR : L ≤ R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hF : ∀ q ∈ Set.Icc a R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ r : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a R)))
    (hcandidate_bound : ∀ q ∈ Set.Icc L R,
      ‖weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F q‖ ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc L R, ∀ t ∈ Set.Icc L R,
        ‖weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F s -
            weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t‖ ≤
          H * Real.sqrt |s - t| := by
  let delta : ℝ := L - a
  let rho : ℝ := min (delta / 2) 1
  let CH : ℝ := weightedMovingHeatGeneratorHorizonConst eta c (R - a) *
    delta⁻¹ * ‖Z₀‖
  let CD : ℝ :=
    3 * Real.exp (|eta ^ 2 - c * eta| * (R - a)) * K +
      2 * weightedMovingHeatGeneratorHorizonConst eta c (R - a) * K *
        Real.sqrt (R - a)
  let C : ℝ := CH + CD
  have hdelta : 0 < delta := by dsimp only [delta]; linarith
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min (by positivity) zero_lt_one
  have hRa : 0 ≤ R - a := by linarith
  have hGen : 0 ≤ weightedMovingHeatGeneratorHorizonConst eta c (R - a) :=
    weightedMovingHeatGeneratorHorizonConst_nonneg hRa
  have hCH : 0 ≤ CH := by
    dsimp only [CH]
    positivity
  have hCD : 0 ≤ CD := by
    dsimp only [CD]
    positivity
  have hC : 0 ≤ C := add_nonneg hCH hCD
  apply exists_uniform_sqrt_holder_of_local_and_bound hrho hC hB
    hcandidate_bound
  intro s hs t ht hst hstepSmall
  have has : a ≤ s := haL.le.trans hs.1
  have hat : a ≤ t := has.trans hst.le
  have htR : t ≤ R := ht.2
  have hstep : 0 < t - s := sub_pos.mpr hst
  have hsmall : t - s ≤ min (delta / 2) 1 := by
    simpa only [rho] using hstepSmall
  have hsInterior : a + delta ≤ s := by
    dsimp only [delta]
    linarith [hs.1]
  have hhomRaw := weightedMovingHeatL2Semigroup_sub_norm_le_of_positive_lag
    (eta := eta) (c := c) (H := R - a)
      (r := s - a) (h := t - s)
      (sub_pos.mpr (haL.trans_le hs.1)) hstep.le (by linarith [htR]) Z₀
  have hinv : (s - a)⁻¹ ≤ delta⁻¹ := by
    have hda : 0 < delta := hdelta
    have hds : delta ≤ s - a := by dsimp only [delta]; linarith [hs.1]
    simpa only [one_div] using one_div_le_one_div_of_le hda hds
  have hstep1 : t - s ≤ 1 :=
    hsmall.trans (min_le_right _ _)
  have hleSqrt : t - s ≤ Real.sqrt (t - s) := by
    rw [Real.le_sqrt' hstep]
    nlinarith
  have hhom :
      ‖weightedMovingHeatL2Semigroup eta c (t - a) Z₀ -
          weightedMovingHeatL2Semigroup eta c (s - a) Z₀‖ ≤
        CH * Real.sqrt (t - s) := by
    calc
      ‖weightedMovingHeatL2Semigroup eta c (t - a) Z₀ -
          weightedMovingHeatL2Semigroup eta c (s - a) Z₀‖ =
        ‖weightedMovingHeatL2Semigroup eta c ((s - a) + (t - s)) Z₀ -
          weightedMovingHeatL2Semigroup eta c (s - a) Z₀‖ := by
            congr 3
            ring_nf
      _ ≤ (weightedMovingHeatGeneratorHorizonConst eta c (R - a) *
          (s - a)⁻¹ * ‖Z₀‖) * (t - s) := hhomRaw
      _ ≤ CH * (t - s) := by
        apply mul_le_mul_of_nonneg_right _ hstep.le
        dsimp only [CH]
        gcongr
      _ ≤ CH * Real.sqrt (t - s) :=
        mul_le_mul_of_nonneg_left hleSqrt hCH
  have hduh :=
    weightedMovingHeatL2Semigroup_duhamel_sub_norm_le_sqrt_of_history_measurable
      (eta := eta) (c := c) hdelta hK hsInterior hst.le htR hstep hsmall
        hF hhist_meas
  unfold weightedMovingHeatFullGeneratorCandidate
  calc
    ‖(weightedMovingHeatL2Semigroup eta c (t - a) Z₀ +
          ∫ q in a..t,
            weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
        (weightedMovingHeatL2Semigroup eta c (s - a) Z₀ +
          ∫ q in a..s,
            weightedMovingHeatL2Semigroup eta c (s - q) (F q))‖ ≤
      ‖weightedMovingHeatL2Semigroup eta c (t - a) Z₀ -
          weightedMovingHeatL2Semigroup eta c (s - a) Z₀‖ +
        ‖(∫ q in a..t,
            weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
          ∫ q in a..s,
            weightedMovingHeatL2Semigroup eta c (s - q) (F q)‖ := by
        rw [show
          (weightedMovingHeatL2Semigroup eta c (t - a) Z₀ +
              ∫ q in a..t,
                weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
            (weightedMovingHeatL2Semigroup eta c (s - a) Z₀ +
              ∫ q in a..s,
                weightedMovingHeatL2Semigroup eta c (s - q) (F q)) =
          (weightedMovingHeatL2Semigroup eta c (t - a) Z₀ -
              weightedMovingHeatL2Semigroup eta c (s - a) Z₀) +
            ((∫ q in a..t,
                weightedMovingHeatL2Semigroup eta c (t - q) (F q)) -
              ∫ q in a..s,
                weightedMovingHeatL2Semigroup eta c (s - q) (F q)) by abel]
        exact norm_add_le _ _
    _ ≤ CH * Real.sqrt (t - s) + CD * Real.sqrt (t - s) := by
      exact add_le_add hhom (by simpa only [CD] using hduh)
    _ = C * Real.sqrt (t - s) := by
      dsimp only [C]
      ring
