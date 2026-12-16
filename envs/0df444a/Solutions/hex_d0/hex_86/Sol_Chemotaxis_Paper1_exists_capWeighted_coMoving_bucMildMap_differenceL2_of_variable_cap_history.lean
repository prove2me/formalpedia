-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:33:08.165859+00:00
-- url     : https://prove2.me/submissions/bcdf0c69-1946-40f8-b556-9140d2b3d98e

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_36.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualHistory
import Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib
import Theorems.hex_33.hex_69.Thm_Chemotaxis_Paper1_capWeighted_flux_difference_l2_bounded

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The native Bochner estimate for a whole-line `L²` Duhamel history. -/
theorem wholeLineRealL2_intervalIntegral_norm_le
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ := by
  exact intervalIntegral.norm_integral_le_integral_norm hab
/-- A pointwise scalar majorant for the `L²` norm controls the Bochner
Duhamel history.  All integrability hypotheses are explicit, so this lemma
cannot silently use Mathlib's convention that a non-integrable integral is
zero. -/
theorem wholeLineRealL2_intervalIntegral_norm_le_of_majorant
    {a b : ℝ} (hab : a ≤ b) {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ}
    (hZ : IntervalIntegrable Z volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hmajor : ∀ s ∈ Set.Icc a b, ‖Z s‖ ≤ g s) :
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, g s := by
  calc
    ‖∫ s in a..b, Z s‖ ≤ ∫ s in a..b, ‖Z s‖ :=
      wholeLineRealL2_intervalIntegral_norm_le hab
    _ ≤ ∫ s in a..b, g s :=
      intervalIntegral.integral_mono_on hab hZ.norm hg hmajor
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
/-- A Bochner integral in the whole-line `L²` space agrees almost everywhere
with the pointwise scalar integral of any representative, provided only local
product integrability on finite-measure spatial windows.  No global spatial
`L¹` hypothesis is imposed. -/
theorem wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} [SigmaFinite μ]
    {Z : ι → WholeLineRealL2} {g : ι → ℝ → ℝ}
    (hZint : Integrable Z μ)
    (hrep : ∀ᵐ s ∂μ,
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ι × ℝ => A.indicator (g z.1) z.2)
        (μ.prod volume)) :
    ((((∫ s, Z s ∂μ) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s, g s x ∂μ) := by
  let H : WholeLineRealL2 := ∫ s, Z s ∂μ
  let h : ℝ → ℝ := fun x => ∫ s, g s x ∂μ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hAfin
    exact integrableOn_Lp_of_measure_ne_top H
      fact_one_le_two_ennreal.elim hAfin.ne
  · intro A hA hAfin
    have hprod := hlocal A hA hAfin
    have hxint : Integrable
        (fun x => ∫ s, A.indicator (g s) x ∂μ) volume :=
      hprod.integral_prod_right
    apply (integrable_indicator_iff hA).mp
    refine hxint.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, integral_zero]
  · intro A hA hAfin
    let I : WholeLineRealL2 :=
      indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
    have hinner_integral :
        (⟪I, H⟫ : ℝ) = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := by
      dsimp only [H]
      exact ((innerSL ℝ I).integral_comp_comm hZint).symm
    have hinner_rep : ∀ᵐ s ∂μ,
        (⟪I, Z s⟫ : ℝ) = ∫ x in A, g s x := by
      filter_upwards [hrep] with s hs
      have hI := L2.inner_indicatorConstLp_one hA hAfin.ne (Z s)
      rw [show I = indicatorConstLp 2 hA hAfin.ne (1 : ℝ) by rfl]
      refine hI.trans (setIntegral_congr_ae hA ?_)
      filter_upwards [hs] with x hx
      exact fun _ => hx
    have hswap := integral_integral_swap
      (μ := μ) (ν := volume)
      (f := fun s x => A.indicator (g s) x)
      (hlocal A hA hAfin)
    have hswap' :
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
          ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
      calc
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
            ∫ s, ∫ x, A.indicator (g s) x ∂volume ∂μ := by
          simp only [integral_indicator hA]
        _ = ∫ x, ∫ s, A.indicator (g s) x ∂μ ∂volume := hswap
        _ = ∫ x, A.indicator (fun x => ∫ s, g s x ∂μ) x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx]
          · simp only [Set.indicator_of_notMem hx, integral_zero]
        _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
          rw [integral_indicator hA]
    calc
      (∫ x in A, (H : ℝ → ℝ) x) = (⟪I, H⟫ : ℝ) :=
        (L2.inner_indicatorConstLp_one hA hAfin.ne H).symm
      _ = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := hinner_integral
      _ = ∫ s, ∫ x in A, g s x ∂volume ∂μ :=
        integral_congr_ae hinner_rep
      _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := hswap'
      _ = ∫ x in A, h x ∂volume := by rfl
/-- Interval-integral specialization of the local Bochner/Fubini bridge. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    {a b : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ → ℝ}
    (hZint : IntervalIntegrable Z volume a b)
    (hrep : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator (g z.1) z.2)
        ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ((((∫ s in a..b, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, g s x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  change
    ((((∫ s, Z s ∂(volume.restrict (Set.Ioc a b))) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ s, g s x ∂(volume.restrict (Set.Ioc a b)))
  exact wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hZint)
    hrep hlocal
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The constant-plus-gradient kernel is integrable on every forward time
interval. -/
theorem intervalIntegrable_const_add_mul_invSqrt_sub
    {t C0 C1 : ℝ} :
    IntervalIntegrable
      (fun s : ℝ => C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  exact intervalIntegrable_const.add
    (intervalIntegrable_invSqrt_sub.const_mul C1)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineLogisticSource_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineLogisticSource p u) := by
  unfold wholeLineLogisticSource reactionFun
  exact hu.mul
    (continuous_const.sub
      ((Real.continuous_rpow_const (by linarith [p.hα])).comp hu))
theorem wholeLineCauchyShiftedReaction_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineCauchyShiftedReaction p u) :=
  hu.add (wholeLineLogisticSource_continuous p hu)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
 theorem sqrt_pi_mul_two_div_sqrt_four_pi_mul
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi * t) *
        (2 / Real.sqrt (4 * Real.pi * t)) = 1 := by
  have hpit : 0 < Real.pi * t := by positivity
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr hpit
  have hs4 : Real.sqrt (4 * Real.pi * t) =
      2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hs4]
  field_simp [ne_of_gt hs]
theorem weightedMovingHeatGradientMarkovKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry
        (weightedMovingHeatGradientMarkovKernel eta c t)) := by
  unfold weightedMovingHeatGradientMarkovKernel Function.uncurry
  simp_rw [deriv_heatKernel ht]
  unfold heatKernel
  fun_prop
theorem weightedMovingHeatGradientMarkovKernel_nonneg
    (eta c t x y : ℝ) :
    0 ≤ weightedMovingHeatGradientMarkovKernel eta c t x y := by
  unfold weightedMovingHeatGradientMarkovKernel
  positivity
theorem weightedMovingHeatGradientMarkovKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (weightedMovingHeatGradientMarkovKernel eta c t x) := by
  let a : ℝ := x + (c - 2 * eta) * t
  have h := heatKernel_deriv_abs_translated_integrable ht a
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun y => by
    unfold weightedMovingHeatGradientMarkovKernel
    change Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t (z - y)) a| =
      Real.sqrt (Real.pi * t) *
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|
    rw [deriv_heatKernel_translated_left ht a y]
    rw [deriv_heatKernel ht]
theorem weightedMovingHeatGradientMarkovKernel_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have h := heatKernel_deriv_abs_integral_translated ht
    (x + (c - 2 * eta) * t)
  have heq :
      (fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun y : ℝ =>
        |deriv (fun z : ℝ => heatKernel t (z - y))
          (x + (c - 2 * eta) * t)| := by
    funext y
    rw [deriv_heatKernel_translated_left ht,
      deriv_heatKernel ht]
  rw [heq, h]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
theorem weightedMovingHeatGradientMarkovKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable
      (fun x => weightedMovingHeatGradientMarkovKernel eta c t x y) := by
  let a : ℝ := y - (c - 2 * eta) * t
  have h := (heatKernel_deriv_abs_integrable ht).comp_add_right (-a)
  refine (h.const_mul (Real.sqrt (Real.pi * t))).congr ?_
  exact Eventually.of_forall fun x => by
    unfold weightedMovingHeatGradientMarkovKernel
    dsimp [a]
    ring_nf
theorem weightedMovingHeatGradientMarkovKernel_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, weightedMovingHeatGradientMarkovKernel eta c t x y = 1 := by
  let a : ℝ := y - (c - 2 * eta) * t
  have htranslate := integral_add_right_eq_self
    (μ := (volume : Measure ℝ))
    (fun x : ℝ => |deriv (fun z : ℝ => heatKernel t z) x|) (-a)
  have hbase := heatKernel_deriv_abs_integral ht
  unfold weightedMovingHeatGradientMarkovKernel
  rw [integral_const_mul]
  have heq :
      (fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun x : ℝ =>
        |deriv (fun z : ℝ => heatKernel t z) (x + -a)| := by
    funext x
    congr 2
    dsimp [a]
    ring
  rw [heq, htranslate, hbase]
  exact sqrt_pi_mul_two_div_sqrt_four_pi_mul ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
/-- The square-root cap ratio is bounded by `exp (eta * |x-y|)`, uniformly
in the cap radius `R`. -/
theorem capWeightSqrtRatio_le_exp_abs
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeightSqrtRatio eta R x y ≤ Real.exp (eta * |x - y|) := by
  unfold capWeightSqrtRatio
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hcap := capWeight_le_exp_abs_mul heta R x y
    rw [div_le_iff₀ (capWeight_pos eta R y)]
    calc
      capWeight eta R x ≤
          Real.exp (2 * eta * |x - y|) * capWeight eta R y := hcap
      _ = Real.exp (eta * |x - y|) ^ 2 * capWeight eta R y := by
        rw [pow_two, ← Real.exp_add]
        congr 2
        ring
/-- Exponential tilting identity for the moving Gaussian kernel. -/
theorem weightedMovingHeat_tilt_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
  have h := weightedMovingHeat_conjugation_kernel_identity
    ht theta c x y
  have hexp : Real.exp (theta * (x - y)) =
      Real.exp (-theta * y) * Real.exp (theta * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (theta * (x - y)) * heatKernel t (x + c * t - y) =
        Real.exp (-theta * y) *
          (Real.exp (theta * x) * heatKernel t (x + c * t - y)) := by
      rw [hexp]
      ring
    _ = Real.exp (-theta * y) *
        (weightedMovingHeatGrowth theta c t *
          (weightedMovingHeatMarkovKernel theta c t x y *
            Real.exp (theta * y))) := by rw [h]
    _ = weightedMovingHeatGrowth theta c t *
        weightedMovingHeatMarkovKernel theta c t x y := by
      calc
        Real.exp (-theta * y) *
            (weightedMovingHeatGrowth theta c t *
              (weightedMovingHeatMarkovKernel theta c t x y *
                Real.exp (theta * y))) =
            (Real.exp (-theta * y) * Real.exp (theta * y)) *
              (weightedMovingHeatGrowth theta c t *
                weightedMovingHeatMarkovKernel theta c t x y) := by ring
        _ = weightedMovingHeatGrowth theta c t *
            weightedMovingHeatMarkovKernel theta c t x y := by
          rw [show Real.exp (-theta * y) * Real.exp (theta * y) = 1 by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero]
          ring
theorem exp_mul_abs_le_add_exp
    {eta : ℝ} (_heta : 0 ≤ eta) (r : ℝ) :
    Real.exp (eta * |r|) ≤
      Real.exp (eta * r) + Real.exp (-eta * r) := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hr]
    have heq : eta * -r = -eta * r := by ring
    rw [heq]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
theorem capHeatSchurMass_pos (eta c t : ℝ) :
    0 < capHeatSchurMass eta c t := by
  unfold capHeatSchurMass weightedMovingHeatGrowth
  positivity
theorem capHeatSchurEnvelope_measurable (eta c t : ℝ) :
    Measurable (Function.uncurry (capHeatSchurEnvelope eta c t)) := by
  exact
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable eta c t)).add
    (measurable_const.mul
      (weightedMovingHeatMarkovKernel_measurable (-eta) c t))
theorem capHeatSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    0 ≤ capHeatSchurEnvelope eta c t x y := by
  unfold capHeatSchurEnvelope
  exact add_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht eta c x y))
    (mul_nonneg (Real.exp_nonneg _)
      (weightedMovingHeatMarkovKernel_nonneg ht (-eta) c x y))
theorem capHeatSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatSchurEnvelope eta c t x) := by
  exact
    ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatSchurEnvelope eta c t x y) := by
  exact
    ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul
        (weightedMovingHeatGrowth eta c t)).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul
        (weightedMovingHeatGrowth (-eta) c t))
theorem capHeatSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_row_integrable ht eta c x).const_mul _)
      ((weightedMovingHeatMarkovKernel_row_integrable ht (-eta) c x).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem capHeatSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatSchurEnvelope eta c t x y =
      capHeatSchurMass eta c t := by
  unfold capHeatSchurEnvelope capHeatSchurMass
  rw [integral_add
      ((weightedMovingHeatMarkovKernel_col_integrable ht eta c y).const_mul _)
      ((weightedMovingHeatMarkovKernel_col_integrable ht (-eta) c y).const_mul _),
    integral_const_mul, integral_const_mul,
    weightedMovingHeatMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
/-- The cap-conjugated heat kernel is pointwise dominated by a kernel whose
row and column masses are independent of `R`. -/
theorem capWeightSqrtRatio_mul_movingHeat_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
      capHeatSchurEnvelope eta c t x y := by
  have hheat : 0 ≤ heatKernel t (x + c * t - y) :=
    heatKernel_nonneg ht _
  calc
    capWeightSqrtRatio eta R x y * heatKernel t (x + c * t - y) ≤
        Real.exp (eta * |x - y|) * heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hheat
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        heatKernel t (x + c * t - y) :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hheat
    _ = capHeatSchurEnvelope eta c t x y := by
      rw [add_mul,
        weightedMovingHeat_tilt_kernel_identity ht eta c x y,
        weightedMovingHeat_tilt_kernel_identity ht (-eta) c x y]
      rfl
/-- Differentiating the tilted heat identity introduces the zero-order
conjugation term. -/
theorem weightedMovingHeat_tilt_deriv_kernel_identity
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y) =
      weightedMovingHeatGrowth theta c t *
        (deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have htilt := weightedMovingHeat_tilt_kernel_identity
    ht theta c x y
  rw [deriv_heatKernel ht, deriv_heatKernel ht]
  calc
    Real.exp (theta * (x - y)) *
        (-( (x + c * t - y) / (2 * t)) *
          heatKernel t (x + c * t - y)) =
      (-( (x + c * t - y) / (2 * t))) *
        (Real.exp (theta * (x - y)) *
          heatKernel t (x + c * t - y)) := by ring
    _ = (-( (x + c * t - y) / (2 * t))) *
        (weightedMovingHeatGrowth theta c t *
          weightedMovingHeatMarkovKernel theta c t x y) := by rw [htilt]
    _ = weightedMovingHeatGrowth theta c t *
        (-( (x + (c - 2 * theta) * t - y) / (2 * t)) *
            heatKernel t (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      unfold weightedMovingHeatMarkovKernel
      field_simp [ne_of_gt ht]
      ring
/-- Absolute-value consequence of the differentiated tilt identity. -/
theorem weightedMovingHeat_tilt_deriv_abs_le
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  have hid := weightedMovingHeat_tilt_deriv_kernel_identity
    ht theta c x y
  have hgrowth : 0 ≤ weightedMovingHeatGrowth theta c t :=
    Real.exp_nonneg _
  have hheat : 0 ≤ heatKernel t
      (x + (c - 2 * theta) * t - y) := heatKernel_nonneg ht _
  calc
    Real.exp (theta * (x - y)) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| =
      |Real.exp (theta * (x - y)) *
        deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = weightedMovingHeatGrowth theta c t *
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| := by
        rw [hid, abs_mul, abs_of_nonneg hgrowth]
    _ ≤ weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          |theta| * heatKernel t (x + (c - 2 * theta) * t - y)) := by
      apply mul_le_mul_of_nonneg_left _ hgrowth
      calc
        |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y) -
          theta * heatKernel t (x + (c - 2 * theta) * t - y)| ≤
            |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta * heatKernel t
              (x + (c - 2 * theta) * t - y)| := abs_sub _ _
        _ = |deriv (fun z : ℝ => heatKernel t z)
              (x + (c - 2 * theta) * t - y)| +
            |theta| * heatKernel t
              (x + (c - 2 * theta) * t - y) := by
          rw [abs_mul, abs_of_nonneg hheat]
theorem weightedMovingHeatGradientMarkovKernel_div_sqrt
    {t : ℝ} (ht : 0 < t) (theta c x y : ℝ) :
    weightedMovingHeatGradientMarkovKernel theta c t x y /
        Real.sqrt (Real.pi * t) =
      |deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * theta) * t - y)| := by
  unfold weightedMovingHeatGradientMarkovKernel
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * t))]
theorem tiltedHeatGradientSchurKernel_eq
    {t : ℝ} (ht : 0 < t) (theta rho c x y : ℝ) :
    tiltedHeatGradientSchurKernel theta rho c t x y =
      weightedMovingHeatGrowth theta c t *
        (|deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * theta) * t - y)| +
          rho * heatKernel t (x + (c - 2 * theta) * t - y)) := by
  unfold tiltedHeatGradientSchurKernel weightedMovingHeatMarkovKernel
  rw [weightedMovingHeatGradientMarkovKernel_div_sqrt ht]
theorem tiltedHeatGradientSchurKernel_measurable
    {t : ℝ} (ht : 0 < t) (theta rho c : ℝ) :
    Measurable
      (Function.uncurry (tiltedHeatGradientSchurKernel theta rho c t)) := by
  unfold tiltedHeatGradientSchurKernel Function.uncurry
  have hgrad := weightedMovingHeatGradientMarkovKernel_measurable ht theta c
  have hheat := weightedMovingHeatMarkovKernel_measurable theta c t
  exact measurable_const.mul
    ((hgrad.div_const _).add (measurable_const.mul hheat))
theorem tiltedHeatGradientSchurKernel_nonneg
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c x y : ℝ) :
    0 ≤ tiltedHeatGradientSchurKernel theta rho c t x y := by
  unfold tiltedHeatGradientSchurKernel
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg
      (div_nonneg
        (weightedMovingHeatGradientMarkovKernel_nonneg theta c t x y)
        (Real.sqrt_nonneg _))
      (mul_nonneg hrho
        (weightedMovingHeatMarkovKernel_nonneg ht theta c x y)))
theorem tiltedHeatGradientSchurKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    Integrable (tiltedHeatGradientSchurKernel theta rho c t x) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const _).add
      ((weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    Integrable (fun x => tiltedHeatGradientSchurKernel theta rho c t x y) := by
  unfold tiltedHeatGradientSchurKernel
  exact
    (((weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const _).add
      ((weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho)).const_mul _
theorem tiltedHeatGradientSchurKernel_row_mass
    {t : ℝ} (ht : 0 < t) (theta rho c x : ℝ) :
    ∫ y : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_row_integrable ht theta c x).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_row_integrable ht theta c x).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_row_mass ht,
    weightedMovingHeatMarkovKernel_row_mass ht]
  ring
theorem tiltedHeatGradientSchurKernel_col_mass
    {t : ℝ} (ht : 0 < t) (theta rho c y : ℝ) :
    ∫ x : ℝ, tiltedHeatGradientSchurKernel theta rho c t x y =
      tiltedHeatGradientSchurMass theta rho c t := by
  have hgrad :=
    (weightedMovingHeatGradientMarkovKernel_col_integrable ht theta c y).div_const
      (Real.sqrt (Real.pi * t))
  have hheat :=
    (weightedMovingHeatMarkovKernel_col_integrable ht theta c y).const_mul rho
  unfold tiltedHeatGradientSchurKernel tiltedHeatGradientSchurMass
  rw [integral_const_mul, integral_add hgrad hheat,
    integral_div, integral_const_mul,
    weightedMovingHeatGradientMarkovKernel_col_mass ht,
    weightedMovingHeatMarkovKernel_col_mass ht]
  ring
theorem tiltedHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {rho : ℝ} (hrho : 0 ≤ rho)
    (theta c : ℝ) :
    0 < tiltedHeatGradientSchurMass theta rho c t := by
  unfold tiltedHeatGradientSchurMass weightedMovingHeatGrowth
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity
theorem capHeatGradientSchurMass_pos
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta) (c : ℝ) :
    0 < capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurMass
  exact add_pos
    (tiltedHeatGradientSchurMass_pos ht heta eta c)
    (tiltedHeatGradientSchurMass_pos ht heta (-eta) c)
theorem capHeatGradientSchurEnvelope_measurable
    {t : ℝ} (ht : 0 < t) (eta c : ℝ) :
    Measurable
      (Function.uncurry (capHeatGradientSchurEnvelope eta c t)) :=
  (tiltedHeatGradientSchurKernel_measurable ht eta eta c).add
    (tiltedHeatGradientSchurKernel_measurable ht (-eta) eta c)
theorem capHeatGradientSchurEnvelope_nonneg
    {t : ℝ} (ht : 0 < t) {eta : ℝ} (heta : 0 ≤ eta)
    (c x y : ℝ) :
    0 ≤ capHeatGradientSchurEnvelope eta c t x y := by
  unfold capHeatGradientSchurEnvelope
  exact add_nonneg
    (tiltedHeatGradientSchurKernel_nonneg ht heta eta c x y)
    (tiltedHeatGradientSchurKernel_nonneg ht heta (-eta) c x y)
theorem capHeatGradientSchurEnvelope_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (capHeatGradientSchurEnvelope eta c t x) :=
  (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x).add
    (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x)
theorem capHeatGradientSchurEnvelope_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => capHeatGradientSchurEnvelope eta c t x y) :=
  (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y).add
    (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y)
theorem capHeatGradientSchurEnvelope_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_row_integrable ht eta eta c x)
      (tiltedHeatGradientSchurKernel_row_integrable ht (-eta) eta c x),
    tiltedHeatGradientSchurKernel_row_mass ht,
    tiltedHeatGradientSchurKernel_row_mass ht]
theorem capHeatGradientSchurEnvelope_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, capHeatGradientSchurEnvelope eta c t x y =
      capHeatGradientSchurMass eta c t := by
  unfold capHeatGradientSchurEnvelope capHeatGradientSchurMass
  rw [integral_add
      (tiltedHeatGradientSchurKernel_col_integrable ht eta eta c y)
      (tiltedHeatGradientSchurKernel_col_integrable ht (-eta) eta c y),
    tiltedHeatGradientSchurKernel_col_mass ht,
    tiltedHeatGradientSchurKernel_col_mass ht]
/-- R-uniform pointwise envelope for the cap-conjugated moving heat
gradient.  The `eta * heat` terms are essential: they are the zero-order
terms produced by differentiating the exponential tilts. -/
theorem capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  have hderiv : 0 ≤
      |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
    abs_nonneg _
  calc
    capWeightSqrtRatio eta R x y *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
      Real.exp (eta * |x - y|) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right
        (capWeightSqrtRatio_le_exp_abs heta R x y) hderiv
    _ ≤ (Real.exp (eta * (x - y)) + Real.exp (-eta * (x - y))) *
        |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| :=
      mul_le_mul_of_nonneg_right (exp_mul_abs_le_add_exp heta (x - y)) hderiv
    _ = Real.exp (eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| +
        Real.exp (-eta * (x - y)) *
          |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| := by ring
    _ ≤ tiltedHeatGradientSchurKernel eta eta c t x y +
        tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
      apply add_le_add
      · calc
          Real.exp (eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth eta c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * eta) * t - y)| +
                |eta| * heatKernel t
                  (x + (c - 2 * eta) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht eta c x y
          _ = tiltedHeatGradientSchurKernel eta eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_of_nonneg heta]
      · calc
          Real.exp (-eta * (x - y)) *
              |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)| ≤
            weightedMovingHeatGrowth (-eta) c t *
              (|deriv (fun z : ℝ => heatKernel t z)
                  (x + (c - 2 * (-eta)) * t - y)| +
                |-eta| * heatKernel t
                  (x + (c - 2 * (-eta)) * t - y)) :=
            weightedMovingHeat_tilt_deriv_abs_le ht (-eta) c x y
          _ = tiltedHeatGradientSchurKernel (-eta) eta c t x y := by
            rw [tiltedHeatGradientSchurKernel_eq ht, abs_neg,
              abs_of_nonneg heta]
    _ = capHeatGradientSchurEnvelope eta c t x y := rfl
 theorem capWeightSqrt_div_continuous (eta R : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      capWeightSqrt eta R z.1 / capWeightSqrt eta R z.2) := by
  apply Continuous.div₀
  · exact (capWeightSqrt_continuous eta R).comp continuous_fst
  · exact (capWeightSqrt_continuous eta R).comp continuous_snd
  · intro z
    exact ne_of_gt (capWeightSqrt_pos eta R z.2)
theorem capMovingHeatKernel_measurable (eta R c t : ℝ) :
    Measurable (Function.uncurry (capMovingHeatKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hheat : Measurable (fun z : ℝ × ℝ =>
      heatKernel t (z.1 + c * t - z.2)) := by
    unfold heatKernel
    fun_prop
  exact hratio.mul hheat
theorem capMovingHeatKernel_nonneg
    {t : ℝ} (ht : 0 < t) (eta R c x y : ℝ) :
    0 ≤ capMovingHeatKernel eta R c t x y := by
  unfold capMovingHeatKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (heatKernel_nonneg ht _)
theorem capMovingHeatKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatKernel eta R c t x y ≤
      capHeatSchurEnvelope eta c t x y := by
  unfold capMovingHeatKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeat_le_envelope heta ht R c x y
theorem capMovingHeatGradientKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_measurable
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) :
    Measurable
      (Function.uncurry (capMovingHeatGradientAbsKernel eta R c t)) := by
  have hratio := (capWeightSqrt_div_continuous eta R).measurable
  have hderiv : Measurable (fun z : ℝ × ℝ =>
      |deriv (fun w : ℝ => heatKernel t w) (z.1 + c * t - z.2)|) := by
    simp_rw [deriv_heatKernel ht]
    unfold heatKernel
    fun_prop
  exact hratio.mul hderiv
theorem capMovingHeatGradientAbsKernel_nonneg
    (eta R c t x y : ℝ) :
    0 ≤ capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientAbsKernel
  exact mul_nonneg
    (div_nonneg (capWeightSqrt_pos eta R x).le
      (capWeightSqrt_pos eta R y).le)
    (abs_nonneg _)
theorem capMovingHeatGradientKernel_abs
    (eta R c t x y : ℝ) :
    |capMovingHeatGradientKernel eta R c t x y| =
      capMovingHeatGradientAbsKernel eta R c t x y := by
  unfold capMovingHeatGradientKernel capMovingHeatGradientAbsKernel
  rw [abs_mul, abs_of_nonneg (div_nonneg
    (capWeightSqrt_pos eta R x).le (capWeightSqrt_pos eta R y).le)]
theorem capMovingHeatGradientAbsKernel_le_envelope
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c x y : ℝ) :
    capMovingHeatGradientAbsKernel eta R c t x y ≤
      capHeatGradientSchurEnvelope eta c t x y := by
  unfold capMovingHeatGradientAbsKernel
  rw [← show capWeightSqrtRatio eta R x y =
      capWeightSqrt eta R x / capWeightSqrt eta R y by
    unfold capWeightSqrtRatio capWeightSqrt
    rw [Real.sqrt_div (capWeight_pos eta R x).le]]
  exact capWeightSqrtRatio_mul_movingHeatGradient_le_envelope
    heta ht R c x y
theorem capWeightSqrt_mul_movingFrameHeatOp_eq
    {t : ℝ} (_ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
  rw [show capWeightSqrt eta R x *
      (Real.exp (-t) * ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
    Real.exp (-t) * (capWeightSqrt eta R x *
      ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold capMovingHeatKernel
  field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
theorem capWeightSqrt_mul_movingFrameHeatGradOp_eq
    {t : ℝ} (ht : 0 < t) (eta R c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    capWeightSqrt eta R x * movingFrameHeatGradOp c t f x =
      Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
  unfold movingFrameHeatGradOp wholeLineCauchyHeatGradOp
  rw [← integral_const_mul]
  calc
    (∫ y : ℝ, capWeightSqrt eta R x *
        (Real.exp (-t) *
          (deriv (fun z : ℝ => heatKernel t (z - y)) (x + c * t) * f y))) =
      ∫ y : ℝ, Real.exp (-t) *
        (capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y)) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [deriv_heatKernel_translated_left ht]
        unfold capMovingHeatGradientKernel
        rw [deriv_heatKernel ht]
        field_simp [ne_of_gt (capWeightSqrt_pos eta R y)]
    _ = Real.exp (-t) *
        ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y *
          (capWeightSqrt eta R y * f y) := by
      rw [integral_const_mul]
/-- Actual moving heat operator estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatKernel eta R c t) (capMovingHeatKernel eta R c t)
    (capHeatSchurEnvelope eta c t) q (capHeatSchurMass eta c t)
    (capHeatSchurMass_pos eta c t).le
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_measurable eta R c t)
    (capMovingHeatKernel_nonneg ht eta R c)
    (fun x y => abs_of_nonneg (capMovingHeatKernel_nonneg ht eta R c x y))
    (capMovingHeatKernel_le_envelope heta ht R c)
    (capHeatSchurEnvelope_measurable eta c t)
    (capHeatSchurEnvelope_nonneg ht eta c)
    (capHeatSchurEnvelope_row_integrable ht eta c)
    (capHeatSchurEnvelope_row_mass ht eta c)
    (capHeatSchurEnvelope_col_integrable ht eta c)
    (capHeatSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatOp c t f x),
      capWeightSqrt_mul_movingFrameHeatOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
/-- Actual moving heat-gradient estimate in the cap-weighted raw space. -/
theorem capWeight_movingFrameHeatGradOp_l2_bounded
    {eta t : ℝ} (heta : 0 ≤ eta) (ht : 0 < t)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2) ≤
        (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  have hq_meas : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hq_sq : Integrable (fun y => q y ^ 2) := by
    refine hcap.congr (Eventually.of_forall fun y => ?_)
    change capWeight eta R y * |f y| ^ 2 =
      (capWeightSqrt eta R y * f y) ^ 2
    exact (capWeightSqrt_mul_sq_eq eta R y (f y)).symm
  have hk := absKernel_l2_contraction_of_dominated_envelope
    (capMovingHeatGradientKernel eta R c t)
    (capMovingHeatGradientAbsKernel eta R c t)
    (capHeatGradientSchurEnvelope eta c t) q
    (capHeatGradientSchurMass eta c t)
    (capHeatGradientSchurMass_pos ht heta c).le
    (capMovingHeatGradientKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_measurable ht eta R c)
    (capMovingHeatGradientAbsKernel_nonneg eta R c t)
    (capMovingHeatGradientKernel_abs eta R c t)
    (capMovingHeatGradientAbsKernel_le_envelope heta ht R c)
    (capHeatGradientSchurEnvelope_measurable ht eta c)
    (capHeatGradientSchurEnvelope_nonneg ht heta c)
    (capHeatGradientSchurEnvelope_row_integrable ht eta c)
    (capHeatGradientSchurEnvelope_row_mass ht eta c)
    (capHeatGradientSchurEnvelope_col_integrable ht eta c)
    (capHeatGradientSchurEnvelope_col_mass ht eta c)
    hq_meas hq_sq
  let S : ℝ → ℝ := fun x =>
    ∫ y : ℝ, capMovingHeatGradientKernel eta R c t x y * q y
  have hpoint : ∀ x, capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2 =
        Real.exp (-t) ^ 2 * S x ^ 2 := by
    intro x
    rw [← capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatGradOp c t f x),
      capWeightSqrt_mul_movingFrameHeatGradOp_eq ht]
    dsimp [S, q]
    ring
  have hout : Integrable (fun x => capWeight eta R x *
      |movingFrameHeatGradOp c t f x| ^ 2) := by
    refine (hk.1.const_mul (Real.exp (-t) ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change Real.exp (-t) ^ 2 * S x ^ 2 =
      capWeight eta R x * |movingFrameHeatGradOp c t f x| ^ 2
    exact (hpoint x).symm
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2) =
      Real.exp (-t) ^ 2 * ∫ x : ℝ, S x ^ 2 := by
        simp_rw [hpoint]
        rw [integral_const_mul]
    _ ≤ Real.exp (-t) ^ 2 *
        (capHeatGradientSchurMass eta c t ^ 2 * ∫ y : ℝ, q y ^ 2) :=
      mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ = (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
        ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
      have hqeq : (∫ y : ℝ, q y ^ 2) =
          ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact capWeightSqrt_mul_sq_eq eta R y (f y)
      rw [hqeq]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
 theorem capWeighted_raw_difference_sq_integrable
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
      (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  exact (capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)).symm
 theorem capWeighted_raw_difference_sq_integral_eq
    {eta R : ℝ} {u₂ u₁ : ℝ → ℝ} :
    (∫ x : ℝ, (capWeightSqrt eta R x * (u₂ x - u₁ x)) ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    capWeightSqrt_mul_sq_eq eta R x (u₂ x - u₁ x)
/-- The same cap estimate with the physical chemotaxis coefficient `-chi`
included. -/
theorem capWeighted_chemotaxis_operator_l2_bounded
    (p : CMParams) {M eta R : ℝ}
    (hM : 0 ≤ M) (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        capWeightedChemotaxisOperatorDifference p eta R u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ,
          capWeightedChemotaxisOperatorDifference p eta R u₂ u₁ x ^ 2) ≤
        capWeightedChemotaxisOperatorSquareConstant p M eta *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  have hflux := capWeighted_flux_difference_l2_bounded
    p hM heta_nonneg heta_one hu₂ hu₁ hu₂_mem hu₁_mem hclose
  have hout : Integrable (fun x =>
      capWeightedChemotaxisOperatorDifference p eta R u₂ u₁ x ^ 2) := by
    have hscaled := hflux.1.const_mul (p.χ ^ 2)
    simpa [capWeightedChemotaxisOperatorDifference, mul_pow] using hscaled
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ,
        capWeightedChemotaxisOperatorDifference p eta R u₂ u₁ x ^ 2) =
        p.χ ^ 2 * ∫ x : ℝ,
          capWeightedFluxDifference p eta R u₂ u₁ x ^ 2 := by
      simp_rw [capWeightedChemotaxisOperatorDifference, mul_pow]
      rw [integral_const_mul]
      congr 1
      ring
    _ ≤ p.χ ^ 2 *
        (capWeightedFluxSquareConstant p M eta *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2) :=
      mul_le_mul_of_nonneg_left hflux.2 (sq_nonneg _)
    _ = capWeightedChemotaxisOperatorSquareConstant p M eta *
        ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
      unfold capWeightedChemotaxisOperatorSquareConstant
      ring
/-- A general cap-weighted Lipschitz multiplication estimate.  Keeping this
atom separate lets the physical and shifted reactions share the same
integrability proof. -/
theorem capWeighted_lipschitz_difference_l2_bounded
    {eta R L : ℝ} (hL : 0 ≤ L)
    {u₂ u₁ F₂ F₁ : ℝ → ℝ}
    (hF₂ : Continuous F₂) (hF₁ : Continuous F₁)
    (hpoint : ∀ x, |F₂ x - F₁ x| ≤ L * |u₂ x - u₁ x|)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ∧
      (∫ x : ℝ,
          (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ≤
        L ^ 2 * ∫ x : ℝ,
          capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  let q : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x * (u₂ x - u₁ x)
  have hq : Integrable (fun x => q x ^ 2) := by
    simpa only [q] using capWeighted_raw_difference_sq_integrable hclose
  have hpoint' : ∀ x,
      |capWeightSqrt eta R x * (F₂ x - F₁ x)| ≤ L * |q x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    rw [abs_mul, abs_of_nonneg hw]
    dsimp [q]
    rw [abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |F₂ x - F₁ x| ≤
          capWeightSqrt eta R x * (L * |u₂ x - u₁ x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = L * (capWeightSqrt eta R x * |u₂ x - u₁ x|) := by ring
  have hpoint_sq : ∀ x,
      (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2 ≤
        L ^ 2 * q x ^ 2 := by
    intro x
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hL (abs_nonneg _))).2 (hpoint' x)
    simpa [sq_abs, mul_pow] using hs
  have hdom : Integrable (fun x => L ^ 2 * q x ^ 2) :=
    hq.const_mul _
  have hout_cont : Continuous (fun x =>
      capWeightSqrt eta R x * (F₂ x - F₁ x)) :=
    (capWeightSqrt_continuous eta R).mul (hF₂.sub hF₁)
  have hout : Integrable (fun x =>
      (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) := by
    refine Integrable.mono' hdom
      (hout_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ,
        (capWeightSqrt eta R x * (F₂ x - F₁ x)) ^ 2) ≤
        ∫ x : ℝ, L ^ 2 * q x ^ 2 :=
      integral_mono hout hdom hpoint_sq
    _ = L ^ 2 * ∫ x : ℝ, q x ^ 2 := by rw [integral_const_mul]
    _ = L ^ 2 * ∫ x : ℝ,
        capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
      rw [show (∫ x : ℝ, q x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 by
        simpa only [q] using
          (capWeighted_raw_difference_sq_integral_eq
            (eta := eta) (R := R) (u₂ := u₂) (u₁ := u₁))]
/-- The shifted reaction source used by the Henry restart is cap-weighted
`L²` bounded.  Its constant is independent of `R`. -/
theorem capWeighted_shiftedReaction_difference_l2_bounded
    (p : CMParams) {M eta R : ℝ} (hM : 0 ≤ M)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
        capWeightedShiftedReactionDifference p eta R u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ,
          capWeightedShiftedReactionDifference p eta R u₂ u₁ x ^ 2) ≤
        (1 + reactionLip p.α M) ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  have hL : 0 ≤ 1 + reactionLip p.α M := by
    linarith [reactionLip_nonneg p.hα hM]
  have hpoint : ∀ x,
      |wholeLineCauchyShiftedReaction p u₂ x -
          wholeLineCauchyShiftedReaction p u₁ x| ≤
        (1 + reactionLip p.α M) * |u₂ x - u₁ x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM
      (hu₁_mem x) (hu₂_mem x)
    have hsplit :
        wholeLineCauchyShiftedReaction p u₂ x -
            wholeLineCauchyShiftedReaction p u₁ x =
          (u₂ x - u₁ x) +
            (reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)) := by
      simp only [wholeLineCauchyShiftedReaction, wholeLineLogisticSource]
      ring
    rw [hsplit]
    calc
      |(u₂ x - u₁ x) +
          (reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x))| ≤
          |u₂ x - u₁ x| +
            |reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)| :=
        abs_add_le _ _
      _ ≤ |u₂ x - u₁ x| +
          reactionLip p.α M * |u₂ x - u₁ x| :=
        add_le_add le_rfl hr
      _ = (1 + reactionLip p.α M) * |u₂ x - u₁ x| := by ring
  have hcore := capWeighted_lipschitz_difference_l2_bounded hL
    (u₂ := u₂) (u₁ := u₁)
    (F₂ := wholeLineCauchyShiftedReaction p u₂)
    (F₁ := wholeLineCauchyShiftedReaction p u₁)
    (wholeLineCauchyShiftedReaction_continuous p hu₂.1)
    (wholeLineCauchyShiftedReaction_continuous p hu₁.1)
    hpoint hclose
  simpa only [capWeightedShiftedReactionDifference] using hcore
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
 theorem capWeightedMovingHeat_measurable
    {eta R c t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    AEStronglyMeasurable
      (fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c t f x) volume := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  let J : ℝ × ℝ → ℝ := fun z =>
    capMovingHeatKernel eta R c t z.1 z.2 * q z.2
  have hq : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    exact ((capMovingHeatKernel_measurable eta R c t).aestronglyMeasurable.mul
      (hq.comp measurable_snd).aestronglyMeasurable)
  have hint : AEStronglyMeasurable
      (fun x : ℝ => ∫ y : ℝ, J (x, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have hscaled : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-t) * ∫ y : ℝ, J (x, y)) volume :=
    hint.const_mul _
  refine hscaled.congr (Eventually.of_forall fun x => ?_)
  change (Real.exp (-t) * ∫ y : ℝ,
      capMovingHeatKernel eta R c t x y *
        (capWeightSqrt eta R y * f y)) =
    capWeightSqrt eta R x * movingFrameHeatOp c t f x
  rw [capWeightSqrt_mul_movingFrameHeatOp_eq ht]
 theorem capWeightedMovingHeatGradient_measurable
    {eta R c t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) :
    AEStronglyMeasurable
      (fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c t f x) volume := by
  let q : ℝ → ℝ := fun y => capWeightSqrt eta R y * f y
  let J : ℝ × ℝ → ℝ := fun z =>
    capMovingHeatGradientKernel eta R c t z.1 z.2 * q z.2
  have hq : Measurable q :=
    (capWeightSqrt_continuous eta R).measurable.mul hf
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    exact
      ((capMovingHeatGradientKernel_measurable ht eta R c).aestronglyMeasurable.mul
        (hq.comp measurable_snd).aestronglyMeasurable)
  have hint : AEStronglyMeasurable
      (fun x : ℝ => ∫ y : ℝ, J (x, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have hscaled : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-t) * ∫ y : ℝ, J (x, y)) volume :=
    hint.const_mul _
  refine hscaled.congr (Eventually.of_forall fun x => ?_)
  change (Real.exp (-t) * ∫ y : ℝ,
      capMovingHeatGradientKernel eta R c t x y *
        (capWeightSqrt eta R y * f y)) =
    capWeightSqrt eta R x * movingFrameHeatGradOp c t f x
  rw [capWeightSqrt_mul_movingFrameHeatGradOp_eq ht]
/-- A cap-weighted moving heat slice has an honest `L²` representative.
The norm estimate is linear in an input energy radius `B`, and its constant
is independent of the cap radius `R`. -/
theorem exists_capWeightedMovingHeatL2
    {eta t B : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hB : 0 ≤ B)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2))
    (henergy : (∫ y : ℝ, capWeight eta R y * |f y| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => capWeightSqrt eta R x *
          movingFrameHeatOp c t f x) ∧
      ‖Z‖ ≤ Real.exp (-t) * capHeatSchurMass eta c t * B := by
  have hop := capWeight_movingFrameHeatOp_l2_bounded
    heta ht R c hf hcap
  let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    movingFrameHeatOp c t f x
  have hg_sq : Integrable (fun x => g x ^ 2) := by
    refine hop.1.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    exact (capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatOp c t f x)).symm
  have hg_meas : AEStronglyMeasurable g volume :=
    capWeightedMovingHeat_measurable ht hf
  let Z := wholeLineRealL2OfSqIntegrable g hg_meas hg_sq
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg_sq, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, g x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq g hg_meas hg_sq
  have hint_eq : (∫ x : ℝ, g x ^ 2) =
      ∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatOp c t f x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x
        (movingFrameHeatOp c t f x)
  have hA : 0 ≤ Real.exp (-t) * capHeatSchurMass eta c t :=
    mul_nonneg (Real.exp_nonneg _) (capHeatSchurMass_pos eta c t).le
  have hsq : ‖Z‖ ^ 2 ≤
      (Real.exp (-t) * capHeatSchurMass eta c t * B) ^ 2 := by
    rw [hnormsq, hint_eq]
    calc
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatOp c t f x| ^ 2) ≤
          (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := hop.2
      _ ≤ (Real.exp (-t) * capHeatSchurMass eta c t) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = (Real.exp (-t) * capHeatSchurMass eta c t * B) ^ 2 := by ring
  nlinarith [norm_nonneg Z, mul_nonneg hA hB]
/-- Gradient analogue of `exists_capWeightedMovingHeatL2`.  Its Schur mass
contains the integrable `t⁻¹˲` singularity and is independent of `R`. -/
theorem exists_capWeightedMovingHeatGradientL2
    {eta t B : ℝ} (heta : 0 ≤ eta) (ht : 0 < t) (hB : 0 ≤ B)
    (R c : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hcap : Integrable (fun y => capWeight eta R y * |f y| ^ 2))
    (henergy : (∫ y : ℝ, capWeight eta R y * |f y| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => capWeightSqrt eta R x *
          movingFrameHeatGradOp c t f x) ∧
      ‖Z‖ ≤ Real.exp (-t) * capHeatGradientSchurMass eta c t * B := by
  have hop := capWeight_movingFrameHeatGradOp_l2_bounded
    heta ht R c hf hcap
  let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    movingFrameHeatGradOp c t f x
  have hg_sq : Integrable (fun x => g x ^ 2) := by
    refine hop.1.congr (Eventually.of_forall fun x => ?_)
    dsimp [g]
    exact (capWeightSqrt_mul_sq_eq eta R x
      (movingFrameHeatGradOp c t f x)).symm
  have hg_meas : AEStronglyMeasurable g volume :=
    capWeightedMovingHeatGradient_measurable ht hf
  let Z := wholeLineRealL2OfSqIntegrable g hg_meas hg_sq
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg_sq, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, g x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq g hg_meas hg_sq
  have hint_eq : (∫ x : ℝ, g x ^ 2) =
      ∫ x : ℝ, capWeight eta R x *
        |movingFrameHeatGradOp c t f x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x
        (movingFrameHeatGradOp c t f x)
  have hA : 0 ≤ Real.exp (-t) * capHeatGradientSchurMass eta c t :=
    mul_nonneg (Real.exp_nonneg _)
      (capHeatGradientSchurMass_pos ht heta c).le
  have hsq : ‖Z‖ ^ 2 ≤
      (Real.exp (-t) * capHeatGradientSchurMass eta c t * B) ^ 2 := by
    rw [hnormsq, hint_eq]
    calc
      (∫ x : ℝ, capWeight eta R x *
          |movingFrameHeatGradOp c t f x| ^ 2) ≤
          (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 *
            ∫ y : ℝ, capWeight eta R y * |f y| ^ 2 := hop.2
      _ ≤ (Real.exp (-t) * capHeatGradientSchurMass eta c t) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = (Real.exp (-t) * capHeatGradientSchurMass eta c t * B) ^ 2 := by ring
  nlinarith [norm_nonneg Z, mul_nonneg hA hB]
/-- Pointwise clamping is a contraction in every cap-weighted `L²` space.
This is the step that lets the globally truncated BUC Picard map inherit the
weighted seed, without using the false implication `BUC ⇒ cap-L²`. -/
theorem capWeight_clampProfile_difference_l2_bounded
    {eta R M : ℝ} (hM : 0 ≤ M) {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hclose : Integrable (fun x =>
      capWeight eta R x * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x => capWeight eta R x *
        |wholeLineCauchyClampProfile M u₂ x -
          wholeLineCauchyClampProfile M u₁ x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |wholeLineCauchyClampProfile M u₂ x -
            wholeLineCauchyClampProfile M u₁ x| ^ 2) ≤
        ∫ x : ℝ, capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
  have hpoint : ∀ x,
      capWeight eta R x *
          |wholeLineCauchyClampProfile M u₂ x -
            wholeLineCauchyClampProfile M u₁ x| ^ 2 ≤
        capWeight eta R x * |u₂ x - u₁ x| ^ 2 := by
    intro x
    have hc := (clampIcc_lipschitz M).dist_le_mul (u₂ x) (u₁ x)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hc
    have hsq :
        |wholeLineCauchyClampProfile M u₂ x -
          wholeLineCauchyClampProfile M u₁ x| ^ 2 ≤
          |u₂ x - u₁ x| ^ 2 := by
      exact (sq_le_sq₀ (abs_nonneg _)
        (abs_nonneg _)).2 hc
    exact mul_le_mul_of_nonneg_left hsq (capWeight_pos eta R x).le
  have hclamp₂ := wholeLineCauchyClampProfile_isCUnifBdd hM hu₂
  have hclamp₁ := wholeLineCauchyClampProfile_isCUnifBdd hM hu₁
  have hout_meas : AEStronglyMeasurable (fun x =>
      capWeight eta R x *
        |wholeLineCauchyClampProfile M u₂ x -
          wholeLineCauchyClampProfile M u₁ x| ^ 2) volume :=
    ((capWeight_continuous eta R).mul
      ((hclamp₂.1.sub hclamp₁.1).abs.pow 2)).aestronglyMeasurable
  have hout : Integrable (fun x => capWeight eta R x *
      |wholeLineCauchyClampProfile M u₂ x -
        wholeLineCauchyClampProfile M u₁ x| ^ 2) := by
    refine Integrable.mono' hclose hout_meas ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R x).le (sq_nonneg _))]
      exact hpoint x
  exact ⟨hout, integral_mono hout hclose hpoint⟩
/-- The physical truncated flux commutes with a spatial translation. -/
theorem wholeLineCauchyTruncatedFlux_comp_add_const
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (a x : ℝ) :
    wholeLineCauchyTruncatedFlux p M u (x + a) =
      wholeLineChemotaxisFlux p
        (fun y => wholeLineCauchyClampProfile M u (y + a)) x := by
  let q : ℝ → ℝ := wholeLineCauchyClampProfile M u
  have hq : IsCUnifBdd q :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hu
  have hq0 : ∀ y, 0 ≤ q y := fun y =>
    (wholeLineCauchyClampProfile_mem_Icc hM u y).1
  unfold wholeLineCauchyTruncatedFlux wholeLineChemotaxisFlux
  change q (x + a) ^ p.m * deriv (frozenElliptic p q) (x + a) =
    q (x + a) ^ p.m *
      deriv (frozenElliptic p (fun y => q (y + a))) x
  rw [frozenElliptic_deriv_comp_add_const p hq hq0 a x]
/-- The shifted reaction commutes with the same translation. -/
theorem wholeLineCauchyTruncatedReaction_comp_add_const
    (p : CMParams) {M : ℝ} (u : ℝ → ℝ) (a x : ℝ) :
    wholeLineCauchyTruncatedReaction p M u (x + a) =
      wholeLineCauchyShiftedReaction p
        (fun y => wholeLineCauchyClampProfile M u (y + a)) x := by
  rfl
/-- The translated, truncated chemotaxis source is `L²`-Lipschitz in the
co-moving cap energy.  The constant is independent of `R`, `c`, and `s`. -/
theorem capWeighted_coMovingTruncatedChemotaxis_l2_bounded
    (p : CMParams) {M eta R c s : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (heta_one : eta < 1)
    {u₂ u₁ : ℝ → ℝ} (hu₂ : IsCUnifBdd u₂)
    (hu₁ : IsCUnifBdd u₁)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂ (x + c * s) - u₁ (x + c * s)| ^ 2)) :
    Integrable (fun x =>
        capWeightedCoMovingTruncatedChemotaxisDifference
          p M eta R c s u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ, capWeightedCoMovingTruncatedChemotaxisDifference
          p M eta R c s u₂ u₁ x ^ 2) ≤
        capWeightedChemotaxisOperatorSquareConstant p M eta *
          ∫ x : ℝ, capWeight eta R x *
            |u₂ (x + c * s) - u₁ (x + c * s)| ^ 2 := by
  let q₂ : ℝ → ℝ := fun x => u₂ (x + c * s)
  let q₁ : ℝ → ℝ := fun x => u₁ (x + c * s)
  let v₂ : ℝ → ℝ := wholeLineCauchyClampProfile M q₂
  let v₁ : ℝ → ℝ := wholeLineCauchyClampProfile M q₁
  have hq₂ : IsCUnifBdd q₂ := isCUnifBdd_comp_add_const hu₂ (c * s)
  have hq₁ : IsCUnifBdd q₁ := isCUnifBdd_comp_add_const hu₁ (c * s)
  have hv₂ : IsCUnifBdd v₂ :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hq₂
  have hv₁ : IsCUnifBdd v₁ :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hq₁
  have hv₂_mem : ∀ x, v₂ x ∈ Set.Icc (0 : ℝ) M :=
    wholeLineCauchyClampProfile_mem_Icc hM q₂
  have hv₁_mem : ∀ x, v₁ x ∈ Set.Icc (0 : ℝ) M :=
    wholeLineCauchyClampProfile_mem_Icc hM q₁
  have hclamp := capWeight_clampProfile_difference_l2_bounded
    hM hq₂ hq₁ (by simpa only [q₂, q₁] using hclose)
  have hsource := capWeighted_chemotaxis_operator_l2_bounded
    p hM heta heta_one hv₂ hv₁ hv₂_mem hv₁_mem hclamp.1
  have heq : (fun x =>
      capWeightedCoMovingTruncatedChemotaxisDifference
        p M eta R c s u₂ u₁ x) =
      capWeightedChemotaxisOperatorDifference p eta R v₂ v₁ := by
    funext x
    rw [capWeightedCoMovingTruncatedChemotaxisDifference,
      wholeLineCauchyTruncatedFlux_comp_add_const p hM hu₂ (c * s) x,
      wholeLineCauchyTruncatedFlux_comp_add_const p hM hu₁ (c * s) x]
    change capWeightSqrt eta R x * (-p.χ) *
        (wholeLineChemotaxisFlux p v₂ x -
          wholeLineChemotaxisFlux p v₁ x) =
      (-p.χ) * (capWeightSqrt eta R x *
        (wholeLineChemotaxisFlux p v₂ x -
          wholeLineChemotaxisFlux p v₁ x))
    ring
  have hsq : (fun x =>
      capWeightedCoMovingTruncatedChemotaxisDifference
        p M eta R c s u₂ u₁ x ^ 2) =
      fun x => capWeightedChemotaxisOperatorDifference
        p eta R v₂ v₁ x ^ 2 := by
    funext x
    rw [congrFun heq x]
  rw [hsq]
  exact ⟨hsource.1, hsource.2.trans
    (mul_le_mul_of_nonneg_left hclamp.2
      (by unfold capWeightedChemotaxisOperatorSquareConstant
            capWeightedFluxSquareConstant
          positivity))⟩
/-- The translated, truncated shifted reaction has the parallel cap bound. -/
theorem capWeighted_coMovingTruncatedReaction_l2_bounded
    (p : CMParams) {M eta R c s : ℝ} (hM : 0 ≤ M)
    {u₂ u₁ : ℝ → ℝ} (hu₂ : IsCUnifBdd u₂)
    (hu₁ : IsCUnifBdd u₁)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂ (x + c * s) - u₁ (x + c * s)| ^ 2)) :
    Integrable (fun x =>
        capWeightedCoMovingTruncatedReactionDifference
          p M eta R c s u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ, capWeightedCoMovingTruncatedReactionDifference
          p M eta R c s u₂ u₁ x ^ 2) ≤
        (1 + reactionLip p.α M) ^ 2 *
          ∫ x : ℝ, capWeight eta R x *
            |u₂ (x + c * s) - u₁ (x + c * s)| ^ 2 := by
  let q₂ : ℝ → ℝ := fun x => u₂ (x + c * s)
  let q₁ : ℝ → ℝ := fun x => u₁ (x + c * s)
  let v₂ : ℝ → ℝ := wholeLineCauchyClampProfile M q₂
  let v₁ : ℝ → ℝ := wholeLineCauchyClampProfile M q₁
  have hq₂ : IsCUnifBdd q₂ := isCUnifBdd_comp_add_const hu₂ (c * s)
  have hq₁ : IsCUnifBdd q₁ := isCUnifBdd_comp_add_const hu₁ (c * s)
  have hv₂ : IsCUnifBdd v₂ :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hq₂
  have hv₁ : IsCUnifBdd v₁ :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hq₁
  have hv₂_mem : ∀ x, v₂ x ∈ Set.Icc (0 : ℝ) M :=
    wholeLineCauchyClampProfile_mem_Icc hM q₂
  have hv₁_mem : ∀ x, v₁ x ∈ Set.Icc (0 : ℝ) M :=
    wholeLineCauchyClampProfile_mem_Icc hM q₁
  have hclamp := capWeight_clampProfile_difference_l2_bounded
    hM hq₂ hq₁ (by simpa only [q₂, q₁] using hclose)
  have hsource := capWeighted_shiftedReaction_difference_l2_bounded
    p hM hv₂ hv₁ hv₂_mem hv₁_mem hclamp.1
  have heq : (fun x =>
      capWeightedCoMovingTruncatedReactionDifference
        p M eta R c s u₂ u₁ x) =
      capWeightedShiftedReactionDifference p eta R v₂ v₁ := by
    funext x
    rw [capWeightedCoMovingTruncatedReactionDifference,
      wholeLineCauchyTruncatedReaction_comp_add_const p u₂ (c * s) x,
      wholeLineCauchyTruncatedReaction_comp_add_const p u₁ (c * s) x]
    rfl
  have hsq : (fun x =>
      capWeightedCoMovingTruncatedReactionDifference
        p M eta R c s u₂ u₁ x ^ 2) =
      fun x => capWeightedShiftedReactionDifference
        p eta R v₂ v₁ x ^ 2 := by
    funext x
    rw [congrFun heq x]
  rw [hsq]
  exact ⟨hsource.1, hsource.2.trans
    (mul_le_mul_of_nonneg_left hclamp.2 (sq_nonneg _))⟩
theorem coMovingTruncatedChemotaxisDifference_measurable
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) (c s : ℝ)
    (u₂ u₁ : WholeLineBUC) :
    Measurable (coMovingTruncatedChemotaxisDifference
      p M c s u₂.1 u₁.1) := by
  have hshift : Continuous (fun x : ℝ => x + c * s) := by fun_prop
  have h₂ : Continuous (fun x : ℝ =>
      wholeLineCauchyTruncatedFlux p M u₂.1 (x + c * s)) :=
    (wholeLineCauchyTruncatedFlux_uniformContinuous p hM u₂).continuous.comp
      hshift
  have h₁ : Continuous (fun x : ℝ =>
      wholeLineCauchyTruncatedFlux p M u₁.1 (x + c * s)) :=
    (wholeLineCauchyTruncatedFlux_uniformContinuous p hM u₁).continuous.comp
      hshift
  exact (continuous_const.mul (h₂.sub h₁)).measurable
theorem coMovingTruncatedReactionDifference_measurable
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) (c s : ℝ)
    (u₂ u₁ : WholeLineBUC) :
    Measurable (coMovingTruncatedReactionDifference
      p M c s u₂.1 u₁.1) := by
  have hshift : Continuous (fun x : ℝ => x + c * s) := by fun_prop
  have h₂ : Continuous (fun x : ℝ =>
      wholeLineCauchyTruncatedReaction p M u₂.1 (x + c * s)) :=
    (wholeLineCauchyTruncatedReaction_uniformContinuous p hM u₂).continuous.comp
      hshift
  have h₁ : Continuous (fun x : ℝ =>
      wholeLineCauchyTruncatedReaction p M u₁.1 (x + c * s)) :=
    (wholeLineCauchyTruncatedReaction_uniformContinuous p hM u₁).continuous.comp
      hshift
  exact (h₂.sub h₁).measurable
 theorem capWeightedCoMovingChemotaxis_sq_eq
    (p : CMParams) (M eta R c s : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) :
    capWeight eta R x *
        |coMovingTruncatedChemotaxisDifference p M c s u₂ u₁ x| ^ 2 =
      capWeightedCoMovingTruncatedChemotaxisDifference
        p M eta R c s u₂ u₁ x ^ 2 := by
  rw [← capWeightSqrt_mul_sq_eq eta R x
    (coMovingTruncatedChemotaxisDifference p M c s u₂ u₁ x)]
  unfold coMovingTruncatedChemotaxisDifference
    capWeightedCoMovingTruncatedChemotaxisDifference
  ring
 theorem capWeightedCoMovingReaction_sq_eq
    (p : CMParams) (M eta R c s : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) :
    capWeight eta R x *
        |coMovingTruncatedReactionDifference p M c s u₂ u₁ x| ^ 2 =
      capWeightedCoMovingTruncatedReactionDifference
        p M eta R c s u₂ u₁ x ^ 2 := by
  rw [← capWeightSqrt_mul_sq_eq eta R x
    (coMovingTruncatedReactionDifference p M c s u₂ u₁ x)]
  unfold coMovingTruncatedReactionDifference
    capWeightedCoMovingTruncatedReactionDifference
  rfl
/-- At each positive lag, the cap-conjugated gradient evolution of the
truncated chemotaxis difference has an honest `L²` representative.  The
constant is uniform in the cap radius and in the history time. -/
theorem exists_capWeightedMovingHeatGradient_truncatedChemotaxisL2
    (p : CMParams) {M eta R c s tau B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (heta_one : eta < 1)
    (htau : 0 < tau) (hB : 0 ≤ B) (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c tau
          (coMovingTruncatedChemotaxisDifference
            p M c s u₂.1 u₁.1) x) ∧
      ‖Z‖ ≤ Real.exp (-tau) * capHeatGradientSchurMass eta c tau *
        Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta) * B := by
  let C : ℝ := capWeightedChemotaxisOperatorSquareConstant p M eta
  have hC : 0 ≤ C := by
    dsimp [C]
    unfold capWeightedChemotaxisOperatorSquareConstant
      capWeightedFluxSquareConstant
    positivity
  have hsource := capWeighted_coMovingTruncatedChemotaxis_l2_bounded
    p hM heta heta_one (WholeLineBUC.isCUnifBdd u₂)
      (WholeLineBUC.isCUnifBdd u₁) hclose
  have hcap : Integrable (fun x => capWeight eta R x *
      |coMovingTruncatedChemotaxisDifference p M c s u₂.1 u₁.1 x| ^ 2) := by
    refine hsource.1.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightedCoMovingChemotaxis_sq_eq
      p M eta R c s u₂.1 u₁.1 x).symm
  have hsource_energy : (∫ x : ℝ, capWeight eta R x *
      |coMovingTruncatedChemotaxisDifference p M c s u₂.1 u₁.1 x| ^ 2) ≤
      (Real.sqrt C * B) ^ 2 := by
    have heq : (∫ x : ℝ, capWeight eta R x *
        |coMovingTruncatedChemotaxisDifference p M c s u₂.1 u₁.1 x| ^ 2) =
        ∫ x : ℝ, capWeightedCoMovingTruncatedChemotaxisDifference
          p M eta R c s u₂.1 u₁.1 x ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        capWeightedCoMovingChemotaxis_sq_eq
          p M eta R c s u₂.1 u₁.1 x
    rw [heq]
    calc
      (∫ x : ℝ, capWeightedCoMovingTruncatedChemotaxisDifference
          p M eta R c s u₂.1 u₁.1 x ^ 2) ≤ C * B ^ 2 :=
        hsource.2.trans (mul_le_mul_of_nonneg_left henergy hC)
      _ = (Real.sqrt C * B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC]
  rcases exists_capWeightedMovingHeatGradientL2
      heta htau (mul_nonneg (Real.sqrt_nonneg _) hB) R c
      (coMovingTruncatedChemotaxisDifference_measurable p hM c s u₂ u₁)
      hcap hsource_energy with ⟨Z, hrep, hZ⟩
  refine ⟨Z, hrep, hZ.trans_eq ?_⟩
  dsimp only [C]
  ring
/-- Value-semigroup analogue for the shifted-reaction difference. -/
theorem exists_capWeightedMovingHeat_truncatedReactionL2
    (p : CMParams) {M eta R c s tau B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (htau : 0 < tau) (hB : 0 ≤ B) (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c tau
          (coMovingTruncatedReactionDifference
            p M c s u₂.1 u₁.1) x) ∧
      ‖Z‖ ≤ Real.exp (-tau) * capHeatSchurMass eta c tau *
        (1 + reactionLip p.α M) * B := by
  let L : ℝ := 1 + reactionLip p.α M
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg zero_le_one (reactionLip_nonneg p.hα hM)
  have hsource := capWeighted_coMovingTruncatedReaction_l2_bounded
    p hM (WholeLineBUC.isCUnifBdd u₂)
      (WholeLineBUC.isCUnifBdd u₁) hclose
  have hcap : Integrable (fun x => capWeight eta R x *
      |coMovingTruncatedReactionDifference p M c s u₂.1 u₁.1 x| ^ 2) := by
    refine hsource.1.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightedCoMovingReaction_sq_eq
      p M eta R c s u₂.1 u₁.1 x).symm
  have hsource_energy : (∫ x : ℝ, capWeight eta R x *
      |coMovingTruncatedReactionDifference p M c s u₂.1 u₁.1 x| ^ 2) ≤
      (L * B) ^ 2 := by
    have heq : (∫ x : ℝ, capWeight eta R x *
        |coMovingTruncatedReactionDifference p M c s u₂.1 u₁.1 x| ^ 2) =
        ∫ x : ℝ, capWeightedCoMovingTruncatedReactionDifference
          p M eta R c s u₂.1 u₁.1 x ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        capWeightedCoMovingReaction_sq_eq
          p M eta R c s u₂.1 u₁.1 x
    rw [heq]
    calc
      (∫ x : ℝ, capWeightedCoMovingTruncatedReactionDifference
          p M eta R c s u₂.1 u₁.1 x ^ 2) ≤ L ^ 2 * B ^ 2 :=
        hsource.2.trans (mul_le_mul_of_nonneg_left henergy (sq_nonneg L))
      _ = (L * B) ^ 2 := by rw [mul_pow]
  simpa only [L, mul_assoc] using exists_capWeightedMovingHeatL2
    heta htau (mul_nonneg hL hB) R c
      (coMovingTruncatedReactionDifference_measurable p hM c s u₂ u₁)
      hcap hsource_energy
theorem weightedMovingHeatGrowth_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth eta c tau ≤ capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : eta ^ 2 - c * eta ≤ eta ^ 2 + |c| * eta := by
    have hc : -c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (neg_le_abs c) heta
    linarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
theorem weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    weightedMovingHeatGrowth (-eta) c tau ≤
      capMildGrowthBound eta c T := by
  unfold weightedMovingHeatGrowth capMildGrowthBound
  apply Real.exp_le_exp.mpr
  have hcoef : (-eta) ^ 2 - c * (-eta) ≤
      eta ^ 2 + |c| * eta := by
    have hc : c * eta ≤ |c| * eta :=
      mul_le_mul_of_nonneg_right (le_abs_self c) heta
    nlinarith
  have hA : 0 ≤ eta ^ 2 + |c| * eta := by positivity
  exact (mul_le_mul_of_nonneg_right hcoef htau).trans
    (mul_le_mul_of_nonneg_left htauT hA)
/-- Uniform finite-window bound for the value-semigroup Schur mass. -/
theorem capHeatSchurMass_le_capMildGrowthBound
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htauT : tau ≤ T) :
    capHeatSchurMass eta c tau ≤ 2 * capMildGrowthBound eta c T := by
  unfold capHeatSchurMass
  linarith [weightedMovingHeatGrowth_le_capMildGrowthBound
      (c := c) heta htau htauT,
    weightedMovingHeatGrowth_neg_le_capMildGrowthBound
      (c := c) heta htau htauT]
/-- Uniform finite-window bound for the gradient-semigroup Schur mass,
split into its regular and inverse-square-root parts. -/
theorem capHeatGradientSchurMass_le_capMildKernel
    {eta c tau T : ℝ} (heta : 0 ≤ eta) (htau : 0 < tau)
    (htauT : tau ≤ T) :
    capHeatGradientSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
  let G : ℝ := capMildGrowthBound eta c T
  let b : ℝ := 1 / Real.sqrt (Real.pi * tau) + eta
  have hG₂ := weightedMovingHeatGrowth_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hG₁ := weightedMovingHeatGrowth_neg_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) heta
  have hraw : capHeatGradientSchurMass eta c tau ≤ 2 * G * b := by
    unfold capHeatGradientSchurMass tiltedHeatGradientSchurMass
    dsimp only [G, b] at hG₂ hG₁ ⊢
    calc
      weightedMovingHeatGrowth eta c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) +
          weightedMovingHeatGrowth (-eta) c tau *
            (1 / Real.sqrt (Real.pi * tau) + eta) ≤
          capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) +
            capMildGrowthBound eta c T *
              (1 / Real.sqrt (Real.pi * tau) + eta) :=
        add_le_add (mul_le_mul_of_nonneg_right hG₂ hb)
          (mul_le_mul_of_nonneg_right hG₁ hb)
      _ = 2 * capMildGrowthBound eta c T *
          (1 / Real.sqrt (Real.pi * tau) + eta) := by ring
  have hs : 0 < Real.sqrt (Real.pi * tau) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs4 : Real.sqrt (4 * Real.pi * tau) =
      2 * Real.sqrt (Real.pi * tau) := by
    rw [show 4 * Real.pi * tau = 4 * (Real.pi * tau) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hinv : 1 / Real.sqrt (Real.pi * tau) =
      (2 / Real.sqrt (4 * Real.pi)) *
        tau ^ (-(1 / 2 : ℝ)) := by
    calc
      1 / Real.sqrt (Real.pi * tau) =
          2 / Real.sqrt (4 * Real.pi * tau) := by
        rw [hs4]
        field_simp [ne_of_gt hs]
      _ = (2 / Real.sqrt (4 * Real.pi)) *
          tau ^ (-(1 / 2 : ℝ)) :=
        two_div_sqrt_four_pi_mul_eq_rpow_cauchy htau
  calc
    capHeatGradientSchurMass eta c tau ≤ 2 * G * b := hraw
    _ = 2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
      dsimp only [G, b]
      rw [hinv]
      ring
theorem capMildKernelInvSqrtConstant_nonneg
    (p : CMParams) {M eta T : ℝ} (_hM : 0 ≤ M)
    (_heta : 0 ≤ eta) (_hT : 0 ≤ T) (c : ℝ) :
    0 ≤ capMildKernelInvSqrtConstant p M eta c T := by
  unfold capMildKernelInvSqrtConstant capMildGrowthBound
  positivity
/-- The chemotaxis Duhamel slice has the common finite-window Volterra
majorant. -/
theorem exists_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
    (p : CMParams) {M eta R c s tau T B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (heta_one : eta < 1)
    (htau : 0 < tau) (htauT : tau ≤ T) (hB : 0 ≤ B)
    (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatGradOp c tau
          (coMovingTruncatedChemotaxisDifference
            p M c s u₂.1 u₁.1) x) ∧
      ‖Z‖ ≤
        ((2 * capMildGrowthBound eta c T * eta *
              Real.sqrt
                (capWeightedChemotaxisOperatorSquareConstant p M eta)) +
          capMildKernelInvSqrtConstant p M eta c T *
            tau ^ (-(1 / 2 : ℝ))) * B := by
  let C : ℝ := capWeightedChemotaxisOperatorSquareConstant p M eta
  have hC : 0 ≤ C := by
    dsimp [C]
    unfold capWeightedChemotaxisOperatorSquareConstant
      capWeightedFluxSquareConstant
    positivity
  rcases exists_capWeightedMovingHeatGradient_truncatedChemotaxisL2
      p hM heta heta_one htau hB u₂ u₁ hclose henergy with
    ⟨Z, hrep, hZ⟩
  refine ⟨Z, hrep, hZ.trans ?_⟩
  have hmass := capHeatGradientSchurMass_le_capMildKernel
    (c := c) heta htau htauT
  have hexp : Real.exp (-tau) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr htau.le)
  have hfactor : Real.exp (-tau) * capHeatGradientSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T * eta +
        (2 * capMildGrowthBound eta c T *
          (2 / Real.sqrt (4 * Real.pi))) *
            tau ^ (-(1 / 2 : ℝ)) := by
    exact (mul_le_mul_of_nonneg_right hexp
      (capHeatGradientSchurMass_pos htau heta c).le).trans
        (by simpa using hmass)
  have hsB : 0 ≤ Real.sqrt C * B :=
    mul_nonneg (Real.sqrt_nonneg _) hB
  calc
    Real.exp (-tau) * capHeatGradientSchurMass eta c tau *
          Real.sqrt C * B =
        (Real.exp (-tau) * capHeatGradientSchurMass eta c tau) *
          (Real.sqrt C * B) := by ring
    _ ≤ (2 * capMildGrowthBound eta c T * eta +
          (2 * capMildGrowthBound eta c T *
            (2 / Real.sqrt (4 * Real.pi))) *
              tau ^ (-(1 / 2 : ℝ))) * (Real.sqrt C * B) :=
      mul_le_mul_of_nonneg_right hfactor hsB
    _ = ((2 * capMildGrowthBound eta c T * eta *
              Real.sqrt
                (capWeightedChemotaxisOperatorSquareConstant p M eta)) +
          capMildKernelInvSqrtConstant p M eta c T *
            tau ^ (-(1 / 2 : ℝ))) * B := by
      dsimp only [C]
      unfold capMildKernelInvSqrtConstant
      ring
/-- The shifted-reaction Duhamel slice contributes only to the regular part
of the common Volterra kernel. -/
theorem exists_capWeightedMovingHeat_truncatedReactionL2_le_kernel
    (p : CMParams) {M eta R c s tau T B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (htau : 0 < tau) (htauT : tau ≤ T) (hB : 0 ≤ B)
    (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        movingFrameHeatOp c tau
          (coMovingTruncatedReactionDifference
            p M c s u₂.1 u₁.1) x) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c T *
        (1 + reactionLip p.α M) * B := by
  rcases exists_capWeightedMovingHeat_truncatedReactionL2
      p hM heta htau hB u₂ u₁ hclose henergy with ⟨Z, hrep, hZ⟩
  refine ⟨Z, hrep, hZ.trans ?_⟩
  have hmass := capHeatSchurMass_le_capMildGrowthBound
    (c := c) heta htau.le htauT
  have hexp : Real.exp (-tau) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr htau.le)
  have hfactor : Real.exp (-tau) * capHeatSchurMass eta c tau ≤
      2 * capMildGrowthBound eta c T :=
    (mul_le_mul_of_nonneg_right hexp
      (capHeatSchurMass_pos eta c tau).le).trans (by simpa using hmass)
  have hLB : 0 ≤ (1 + reactionLip p.α M) * B :=
    mul_nonneg
      (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM)) hB
  calc
    Real.exp (-tau) * capHeatSchurMass eta c tau *
          (1 + reactionLip p.α M) * B =
        (Real.exp (-tau) * capHeatSchurMass eta c tau) *
          ((1 + reactionLip p.α M) * B) := by ring
    _ ≤ (2 * capMildGrowthBound eta c T) *
          ((1 + reactionLip p.α M) * B) :=
      mul_le_mul_of_nonneg_right hfactor hLB
    _ = 2 * capMildGrowthBound eta c T *
        (1 + reactionLip p.α M) * B := by ring
 theorem movingFrameHeatOp_sub_eq_buc_heat_sub
    {t : ℝ} (ht : 0 < t) (c : ℝ) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    movingFrameHeatOp c t (fun y => u₂.1 y - u₁.1 y) x =
      (wholeLineCauchyHeatBUCTotal t u₂).1 (x + c * t) -
        (wholeLineCauchyHeatBUCTotal t u₁).1 (x + c * t) := by
  have hlin : wholeLineCauchyHeatBUC t ht (u₂ - u₁) =
      wholeLineCauchyHeatBUC t ht u₂ -
        wholeLineCauchyHeatBUC t ht u₁ := by
    exact (kernelConvBUCLinearMap
      (wholeLineModifiedHeatKernel_continuous ht)
      (wholeLineModifiedHeatKernel_integrable ht)).map_sub u₂ u₁
  have hpoint := congrArg
    (fun w : WholeLineBUC => w.1 (x + c * t)) hlin
  change
    (wholeLineCauchyHeatBUC t ht (u₂ - u₁)).1 (x + c * t) =
      (wholeLineCauchyHeatBUC t ht u₂).1 (x + c * t) -
        (wholeLineCauchyHeatBUC t ht u₁).1 (x + c * t) at hpoint
  have hraw : ((u₂ - u₁).1 : ℝ → ℝ) =
      fun y => u₂.1 y - u₁.1 y := by
    funext y
    rfl
  rw [wholeLineCauchyHeatBUC_apply, wholeLineCauchyHeatBUC_apply,
    wholeLineCauchyHeatBUC_apply, hraw] at hpoint
  simpa only [movingFrameHeatOp,
    wholeLineCauchyHeatBUCTotal, ht, dif_pos,
    wholeLineCauchyHeatBUC_apply] using hpoint
/-- Assemble a homogeneous cap slice and the two honest `L²` Duhamel
histories.  This is the canonical one-step triangle estimate, with the
time-history/Fubini bridge exposed rather than hidden in a package. -/
theorem capWeightedMild_oneStep_l2_of_history
    {t A : ℝ} (ht : 0 ≤ t)
    (Z₀ : WholeLineRealL2) (ZG ZR : ℝ → WholeLineRealL2)
    (f₀ fG fR gG gR : ℝ → ℝ)
    (hZG_int : IntervalIntegrable ZG volume 0 t)
    (hZR_int : IntervalIntegrable ZR volume 0 t)
    (hgG_int : IntervalIntegrable gG volume 0 t)
    (hgR_int : IntervalIntegrable gR volume 0 t)
    (hZ₀ : ‖Z₀‖ ≤ A)
    (hZG : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖ZG s‖ ≤ gG s)
    (hZR : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖ZR s‖ ≤ gR s)
    (hZ₀_rep : ((Z₀ : ℝ → ℝ) =ᵐ[volume] f₀))
    (hZG_rep : (((∫ s in (0 : ℝ)..t, ZG s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fG)
    (hZR_rep : (((∫ s in (0 : ℝ)..t, ZR s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fR) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => f₀ x + fG x + fR x) ∧
      ‖Z‖ ≤ A + ∫ s in (0 : ℝ)..t, (gG s + gR s) := by
  let G : WholeLineRealL2 := ∫ s in (0 : ℝ)..t, ZG s
  let R : WholeLineRealL2 := ∫ s in (0 : ℝ)..t, ZR s
  let Z : WholeLineRealL2 := (Z₀ + G) + R
  have hGnorm : ‖∫ s in (0 : ℝ)..t, ZG s‖ ≤
      ∫ s in (0 : ℝ)..t, gG s :=
    wholeLineRealL2_intervalIntegral_norm_le_of_majorant
      ht hZG_int hgG_int hZG
  have hRnorm : ‖∫ s in (0 : ℝ)..t, ZR s‖ ≤
      ∫ s in (0 : ℝ)..t, gR s :=
    wholeLineRealL2_intervalIntegral_norm_le_of_majorant
      ht hZR_int hgR_int hZR
  refine ⟨Z, ?_, ?_⟩
  · have hadd₀ : (((Z₀ + G : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => Z₀ x + G x) := Lp.coeFn_add Z₀ G
    have hadd₁ : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (Z₀ + G) x + R x) := by
      exact Lp.coeFn_add (Z₀ + G) R
    filter_upwards [hadd₀, hadd₁, hZ₀_rep, hZG_rep, hZR_rep]
      with x ha₀ ha₁ h₀ hG hR
    calc
      Z x = (Z₀ + G) x + R x := ha₁
      _ = (Z₀ x + G x) + R x := by rw [ha₀]
      _ = f₀ x + fG x + fR x := by
        dsimp only [G, R] at hG hR ⊢
        rw [h₀, hG, hR]
  · calc
      ‖Z‖ ≤ ‖Z₀‖ + ‖∫ s in (0 : ℝ)..t, ZG s‖ +
          ‖∫ s in (0 : ℝ)..t, ZR s‖ := by
        dsimp only [Z, G, R]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ A + (∫ s in (0 : ℝ)..t, gG s) +
          ∫ s in (0 : ℝ)..t, gR s := by linarith
      _ = A + ∫ s in (0 : ℝ)..t, (gG s + gR s) := by
        rw [intervalIntegral.integral_add hgG_int hgR_int]
        ring
 theorem bucMildMap_difference_decompose
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀₂ u₀₁ : WholeLineBUC) (U₂ U₁ : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineCauchyBUCMildMap p hM hT u₀₂ U₂ z).1 x -
        (wholeLineCauchyBUCMildMap p hM hT u₀₁ U₁ z).1 x =
      ((wholeLineCauchyHeatBUCTotal z.1 u₀₂).1 x -
          (wholeLineCauchyHeatBUCTotal z.1 u₀₁).1 x) +
        (-p.χ) *
          ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ z.1).1 x -
            (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ z.1).1 x) +
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ z.1).1 x -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ z.1).1 x) := by
  rw [wholeLineCauchyBUCMildMap_apply,
    wholeLineCauchyBUCMildMap_apply]
  change
    ((wholeLineCauchyHeatBUCTotal z.1 u₀₂).1 x +
          (-p.χ) *
            (wholeLineCauchyGradientDuhamelBUC p hM hT U₂ z.1).1 x +
          (wholeLineCauchyValueDuhamelBUC p hM hT U₂ z.1).1 x) -
        ((wholeLineCauchyHeatBUCTotal z.1 u₀₁).1 x +
          (-p.χ) *
            (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ z.1).1 x +
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ z.1).1 x) = _
  ring
/-- Canonical BUC one-step difference, realized in the cap-weighted `L²`
space.  The homogeneous term is built from the actual BUC initial data.  The
two time-history representatives remain explicit: this is precisely the
strong-measurability/Fubini bridge that must be supplied by a trajectory-level
construction rather than inferred from pointwise-in-time `L²` existence. -/
theorem exists_capWeighted_coMoving_bucMildMap_differenceL2_of_history
    (p : CMParams) {M eta c T B₀ : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    (R : ℝ) (u₀₂ u₀₁ : WholeLineBUC)
    (U₂ U₁ : WholeLineBUCTrajectory T) (z : Set.Icc (0 : ℝ) T)
    (hz : 0 < z.1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (ZG ZR : ℝ → WholeLineRealL2) (gG gR : ℝ → ℝ)
    (hZG_int : IntervalIntegrable ZG volume 0 z.1)
    (hZR_int : IntervalIntegrable ZR volume 0 z.1)
    (hgG_int : IntervalIntegrable gG volume 0 z.1)
    (hgR_int : IntervalIntegrable gR volume 0 z.1)
    (hZG : ∀ s ∈ Set.Icc (0 : ℝ) z.1, ‖ZG s‖ ≤ gG s)
    (hZR : ∀ s ∈ Set.Icc (0 : ℝ) z.1, ‖ZR s‖ ≤ gR s)
    (hZG_rep : (((∫ s in (0 : ℝ)..z.1, ZG s) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] fun x =>
      capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1)))
    (hZR_rep : (((∫ s in (0 : ℝ)..z.1, ZR s) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] fun x =>
      capWeightSqrt eta R x *
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1))) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildMap p hM hT u₀₂ U₂ z).1
              (x + c * z.1) -
            (wholeLineCauchyBUCMildMap p hM hT u₀₁ U₁ z).1
              (x + c * z.1))) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c T * B₀ +
        ∫ s in (0 : ℝ)..z.1, (gG s + gR s) := by
  rcases exists_capWeightedMovingHeatL2 heta hz hB₀ R c hdata_meas
      hdata_cap hdata_energy with ⟨Z₀, hZ₀_rep, hZ₀_bound⟩
  have hZ₀_rep' : ((Z₀ : ℝ → ℝ) =ᵐ[volume] fun x =>
      capWeightSqrt eta R x *
        ((wholeLineCauchyHeatBUCTotal z.1 u₀₂).1 (x + c * z.1) -
          (wholeLineCauchyHeatBUCTotal z.1 u₀₁).1 (x + c * z.1))) :=
    hZ₀_rep.trans (Eventually.of_forall fun x => by
      change capWeightSqrt eta R x *
          movingFrameHeatOp c z.1
            (fun y => u₀₂.1 y - u₀₁.1 y) x =
        capWeightSqrt eta R x *
          ((wholeLineCauchyHeatBUCTotal z.1 u₀₂).1 (x + c * z.1) -
            (wholeLineCauchyHeatBUCTotal z.1 u₀₁).1 (x + c * z.1))
      rw [movingFrameHeatOp_sub_eq_buc_heat_sub hz])
  have hmass := capHeatSchurMass_le_capMildGrowthBound
    (c := c) heta hz.le z.2.2
  have hexp : Real.exp (-z.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)
  have hfactor : Real.exp (-z.1) * capHeatSchurMass eta c z.1 ≤
      2 * capMildGrowthBound eta c T :=
    (mul_le_mul_of_nonneg_right hexp
      (capHeatSchurMass_pos eta c z.1).le).trans (by simpa using hmass)
  have hZ₀_bound' : ‖Z₀‖ ≤ 2 * capMildGrowthBound eta c T * B₀ :=
    hZ₀_bound.trans (mul_le_mul_of_nonneg_right hfactor hB₀)
  rcases capWeightedMild_oneStep_l2_of_history hz.le Z₀ ZG ZR
      (fun x => capWeightSqrt eta R x *
        ((wholeLineCauchyHeatBUCTotal z.1 u₀₂).1 (x + c * z.1) -
          (wholeLineCauchyHeatBUCTotal z.1 u₀₁).1 (x + c * z.1)))
      (fun x => capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1)))
      (fun x => capWeightSqrt eta R x *
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1)))
      gG gR hZG_int hZR_int hgG_int hgR_int hZ₀_bound' hZG hZR
      hZ₀_rep' hZG_rep hZR_rep with ⟨Z, hZ_rep, hZ_bound⟩
  refine ⟨Z, hZ_rep.trans ?_, hZ_bound⟩
  filter_upwards with x
  rw [bucMildMap_difference_decompose]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Scalar heat convolution preserves pointwise differences of BUC inputs.
This is stated at the scalar operator level to avoid the duplicate additive
instances carried by the reducible BUC submodule abbreviation. -/
theorem wholeLineCauchyHeatOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatOp t u₂.1 x -
        wholeLineCauchyHeatOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatKernel_continuous ht)
    (wholeLineModifiedHeatKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
/-- Scalar heat-gradient convolution preserves pointwise differences of BUC
inputs. -/
theorem wholeLineCauchyHeatGradOp_sub_buc
    {t : ℝ} (ht : 0 < t) (u₂ u₁ : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatGradOp t (fun y => u₂.1 y - u₁.1 y) x =
      wholeLineCauchyHeatGradOp t u₂.1 x -
        wholeLineCauchyHeatGradOp t u₁.1 x := by
  let D : WholeLineBUC := ⟨u₂.1 - u₁.1, u₂.2.sub u₁.2⟩
  have hconv := kernelConvVal_sub
    (wholeLineModifiedHeatGradientKernel_continuous ht)
    (wholeLineModifiedHeatGradientKernel_integrable ht) u₂.1 u₁.1 x
  have hD := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht D x
  have h₂ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₂ x
  have h₁ := kernelConvVal_wholeLineModifiedHeatGradientKernel_eq ht u₁ x
  rw [hD, h₂, h₁] at hconv
  exact hconv
/-- The heat-gradient convolution commutes with scalar multiplication for a
BUC input. -/
theorem wholeLineCauchyHeatGradOp_const_mul_buc
    {t : ℝ} (a : ℝ) (u : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyHeatGradOp t (fun y => a * u.1 y) x =
      a * wholeLineCauchyHeatGradOp t u.1 x := by
  unfold wholeLineCauchyHeatGradOp
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  ring
theorem capWeightedPicardChemotaxisHistoryRaw_eq_gradientBUCIntegrand
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    capWeightedPicardChemotaxisHistoryRaw
        p hM hT eta R c U₂ U₁ t s x =
      capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s).1
            (x + c * t) -
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s).1
            (x + c * t)) := by
  have htau : 0 < t - s := sub_pos.mpr hst
  let F₂ : WholeLineBUC := wholeLineCauchyFluxSourceTrajectory p hM hT U₂ s
  let F₁ : WholeLineBUC := wholeLineCauchyFluxSourceTrajectory p hM hT U₁ s
  have hshift := wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t - s) (c * s) (fun y => (-p.χ) * (F₂.1 y - F₁.1 y))
      (x + c * (t - s))
  have hpoint :
      wholeLineCauchyHeatGradOp (t - s)
          (fun y => (-p.χ) * (F₂.1 y - F₁.1 y))
          (x + c * t) =
        wholeLineCauchyHeatGradOp (t - s)
          (fun y => (-p.χ) *
            (F₂.1 (y + c * s) - F₁.1 (y + c * s)))
          (x + c * (t - s)) := by
    simpa only [show x + c * (t - s) + c * s = x + c * t by ring]
      using hshift
  have hlinx : wholeLineCauchyHeatGradOp (t - s)
        (fun y => (-p.χ) * (F₂.1 y - F₁.1 y)) (x + c * t) =
      (-p.χ) *
        (wholeLineCauchyHeatGradOp (t - s) F₂.1 (x + c * t) -
          wholeLineCauchyHeatGradOp (t - s) F₁.1 (x + c * t)) := by
    let D : WholeLineBUC := ⟨F₂.1 - F₁.1, F₂.2.sub F₁.2⟩
    calc
      wholeLineCauchyHeatGradOp (t - s)
          (fun y => (-p.χ) * (F₂.1 y - F₁.1 y)) (x + c * t) =
          (-p.χ) * wholeLineCauchyHeatGradOp (t - s) D.1
            (x + c * t) := by
        simpa [D] using wholeLineCauchyHeatGradOp_const_mul_buc
          (t := t - s) (-p.χ) D (x + c * t)
      _ = _ := by
        have hDsub :
            wholeLineCauchyHeatGradOp (t - s) D.1 (x + c * t) =
              wholeLineCauchyHeatGradOp (t - s) F₂.1 (x + c * t) -
                wholeLineCauchyHeatGradOp (t - s) F₁.1 (x + c * t) := by
          exact wholeLineCauchyHeatGradOp_sub_buc htau F₂ F₁ (x + c * t)
        rw [hDsub]
  unfold capWeightedPicardChemotaxisHistoryRaw
    movingFrameHeatGradOp coMovingTruncatedChemotaxisDifference
  change capWeightSqrt eta R x *
      wholeLineCauchyHeatGradOp (t - s)
        (fun y => (-p.χ) * (F₂.1 (y + c * s) - F₁.1 (y + c * s)))
        (x + c * (t - s)) = _
  rw [← hpoint, hlinx]
  have hI₂ :
      (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s).1
          (x + c * t) =
        wholeLineCauchyHeatGradOp (t - s) F₂.1 (x + c * t) := by
    simp [wholeLineCauchyGradientBUCIntegrand,
      wholeLineCauchyHeatGradientBUCTotal, htau, F₂]
  have hI₁ :
      (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s).1
          (x + c * t) =
        wholeLineCauchyHeatGradOp (t - s) F₁.1 (x + c * t) := by
    simp [wholeLineCauchyGradientBUCIntegrand,
      wholeLineCauchyHeatGradientBUCTotal, htau, F₁]
  rw [hI₂, hI₁]
  ring
theorem capWeightedPicardReactionHistoryRaw_eq_valueBUCIntegrand
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    capWeightedPicardReactionHistoryRaw
        p hM hT eta R c U₂ U₁ t s x =
      capWeightSqrt eta R x *
        ((wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s).1
            (x + c * t) -
          (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s).1
            (x + c * t)) := by
  have htau : 0 < t - s := sub_pos.mpr hst
  let F₂ : WholeLineBUC := wholeLineCauchyReactionSourceTrajectory p hM hT U₂ s
  let F₁ : WholeLineBUC := wholeLineCauchyReactionSourceTrajectory p hM hT U₁ s
  have hshift := wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t - s) (c * s) (fun y => F₂.1 y - F₁.1 y)
      (x + c * (t - s))
  have hpoint :
      wholeLineCauchyHeatOp (t - s) (fun y => F₂.1 y - F₁.1 y)
          (x + c * t) =
        wholeLineCauchyHeatOp (t - s)
          (fun y => F₂.1 (y + c * s) - F₁.1 (y + c * s))
          (x + c * (t - s)) := by
    simpa only [show x + c * (t - s) + c * s = x + c * t by ring]
      using hshift
  have hlinx : wholeLineCauchyHeatOp (t - s)
        (fun y => F₂.1 y - F₁.1 y) (x + c * t) =
      wholeLineCauchyHeatOp (t - s) F₂.1 (x + c * t) -
        wholeLineCauchyHeatOp (t - s) F₁.1 (x + c * t) := by
    exact wholeLineCauchyHeatOp_sub_buc htau F₂ F₁ (x + c * t)
  unfold capWeightedPicardReactionHistoryRaw
    movingFrameHeatOp coMovingTruncatedReactionDifference
  change capWeightSqrt eta R x *
      wholeLineCauchyHeatOp (t - s)
        (fun y => F₂.1 (y + c * s) - F₁.1 (y + c * s))
        (x + c * (t - s)) = _
  rw [← hpoint, hlinx]
  have hI₂ :
      (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s).1
          (x + c * t) =
        wholeLineCauchyHeatOp (t - s) F₂.1 (x + c * t) := by
    simp [wholeLineCauchyValueBUCIntegrand,
      wholeLineCauchyHeatBUCTotal, htau, F₂]
  have hI₁ :
      (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s).1
          (x + c * t) =
        wholeLineCauchyHeatOp (t - s) F₁.1 (x + c * t) := by
    simp [wholeLineCauchyValueBUCIntegrand,
      wholeLineCauchyHeatBUCTotal, htau, F₁]
  rw [hI₂, hI₁]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Turn an arbitrary existential `L²` representative into the canonical
representative, retaining its norm bound. -/
theorem exists_sqIntegrable_canonicalRealL2_norm_le_of_exists_ae
    {g : ℝ → ℝ} {B : ℝ}
    (h : ∃ Z : WholeLineRealL2,
      (((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g) ∧ ‖Z‖ ≤ B) :
    ∃ (hgmeas : AEStronglyMeasurable g volume)
      (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume),
      ‖wholeLineRealL2OfSqIntegrable g hgmeas hg2‖ ≤ B := by
  rcases h with ⟨Z, hrep, hZ⟩
  have hgmeas : AEStronglyMeasurable g volume :=
    (Lp.memLp Z).1.congr hrep
  have hgmem : MemLp g 2 volume :=
    (memLp_congr_ae hrep).1 (Lp.memLp Z)
  have hg2 : Integrable (fun x : ℝ => g x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hgmeas).1 hgmem
  refine ⟨hgmeas, hg2, ?_⟩
  have hcanon : wholeLineRealL2OfSqIntegrable g hgmeas hg2 = Z := by
    apply Lp.ext
    exact (wholeLineRealL2OfSqIntegrable_coe_ae g hgmeas hg2).trans hrep.symm
  rw [hcanon]
  exact hZ
/-- Canonical form of the already proved chemotaxis slice estimate. -/
theorem exists_canonical_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
    (p : CMParams) {M eta R c s tau T B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (heta_one : eta < 1)
    (htau : 0 < tau) (htauT : tau ≤ T) (hB : 0 ≤ B)
    (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
      movingFrameHeatGradOp c tau
        (coMovingTruncatedChemotaxisDifference
          p M c s u₂.1 u₁.1) x
    ∃ (hgmeas : AEStronglyMeasurable g volume)
      (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume),
      ‖wholeLineRealL2OfSqIntegrable g hgmeas hg2‖ ≤
        ((2 * capMildGrowthBound eta c T * eta *
              Real.sqrt
                (capWeightedChemotaxisOperatorSquareConstant p M eta)) +
          capMildKernelInvSqrtConstant p M eta c T *
            tau ^ (-(1 / 2 : ℝ))) * B := by
  dsimp only
  apply exists_sqIntegrable_canonicalRealL2_norm_le_of_exists_ae
  exact exists_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
    p hM heta heta_one htau htauT hB u₂ u₁ hclose henergy
/-- Canonical form of the already proved reaction slice estimate. -/
theorem exists_canonical_capWeightedMovingHeat_truncatedReactionL2_le_kernel
    (p : CMParams) {M eta R c s tau T B : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (htau : 0 < tau) (htauT : tau ≤ T) (hB : 0 ≤ B)
    (u₂ u₁ : WholeLineBUC)
    (hclose : Integrable (fun x => capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2))
    (henergy : (∫ x : ℝ, capWeight eta R x *
      |u₂.1 (x + c * s) - u₁.1 (x + c * s)| ^ 2) ≤ B ^ 2) :
    let g : ℝ → ℝ := fun x => capWeightSqrt eta R x *
      movingFrameHeatOp c tau
        (coMovingTruncatedReactionDifference
          p M c s u₂.1 u₁.1) x
    ∃ (hgmeas : AEStronglyMeasurable g volume)
      (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume),
      ‖wholeLineRealL2OfSqIntegrable g hgmeas hg2‖ ≤
        2 * capMildGrowthBound eta c T *
          (1 + reactionLip p.α M) * B := by
  dsimp only
  apply exists_sqIntegrable_canonicalRealL2_norm_le_of_exists_ae
  exact exists_capWeightedMovingHeat_truncatedReactionL2_le_kernel
    p hM heta htau htauT hB u₂ u₁ hclose henergy
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
 def wholeLineBUCSpatialCutoff
    (n : ℕ) (F : WholeLineBUC) (x : ℝ) : ℝ :=
  (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator F.1 x
 theorem wholeLineBUCSpatialCutoff_aestronglyMeasurable
    (n : ℕ) (F : WholeLineBUC) :
    AEStronglyMeasurable (wholeLineBUCSpatialCutoff n F) volume := by
  exact F.1.continuous.aestronglyMeasurable.indicator measurableSet_Icc
 theorem wholeLineBUCSpatialCutoff_sq_integrable
    (n : ℕ) (F : WholeLineBUC) :
    Integrable (fun x : ℝ => wholeLineBUCSpatialCutoff n F x ^ 2) volume := by
  let A : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  have hbase : IntegrableOn (fun x : ℝ => F.1 x ^ 2) A volume := by
    refine Measure.integrableOn_of_bounded
      (s := A) (μ := volume) (f := fun x : ℝ => F.1 x ^ 2)
      (M := ‖F‖ ^ 2) ?_ ?_ ?_
    · simp [A, Real.volume_Icc]
    · exact F.1.continuous.pow 2 |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (norm_nonneg F)] using
          WholeLineBUC.abs_apply_le_norm F x)
  have hi := hbase.integrable_indicator measurableSet_Icc
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
  split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_eq
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) =
      ∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2 := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
    split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_le
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) ≤
      (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
  rw [wholeLineBUCSpatialCutoff_sub_sq_integral_eq]
  have hcont : AEStronglyMeasurable (fun x : ℝ => (F.1 x - G.1 x) ^ 2) volume :=
    (F.1.continuous.sub G.1.continuous).pow 2 |>.aestronglyMeasurable
  have hfun : IntegrableOn (fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume := by
    refine Measure.integrableOn_of_bounded
      (s := Set.Icc (-(n : ℝ)) (n : ℝ)) (μ := volume)
      (f := fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (M := ‖F - G‖ ^ 2) ?_ hcont ?_
    · simp [Real.volume_Icc]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
        exact WholeLineBUC.abs_apply_le_norm (F - G) x
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
  have hconst : IntegrableOn (fun _x : ℝ => ‖F - G‖ ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  calc
    (∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2) ≤
        ∫ _x in Set.Icc (-(n : ℝ)) (n : ℝ), ‖F - G‖ ^ 2 := by
      apply setIntegral_mono_on hfun hconst
      · exact measurableSet_Icc
      · intro x hx
        have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
          exact WholeLineBUC.abs_apply_le_norm (F - G) x
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
    _ = (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [ENNReal.toReal_ofReal (by linarith :
        (0 : ℝ) ≤ (n : ℝ) - -(n : ℝ))]
      simp only [smul_eq_mul]
      ring
 theorem wholeLineBUC_norm_sub_eq_dist (F G : WholeLineBUC) :
    ‖F - G‖ = dist F G := by
  change ‖(F - G).1‖ = dist F.1 G.1
  change ‖F.1 - G.1‖ = dist F.1 G.1
  exact (dist_eq_norm F.1 G.1).symm
 theorem wholeLineBUCSpatialCutoff_eventually_eq
    (F : WholeLineBUC) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, wholeLineBUCSpatialCutoff n F x = F.1 x := by
  rcases exists_nat_ge |x| with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxabs : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    exact ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hxabs⟩
  exact Set.indicator_of_mem hx _
 theorem wholeLineRealL2OfSqIntegrable_norm_sub_sq
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume) :
    ‖wholeLineRealL2OfSqIntegrable f hf_meas hf2 -
        wholeLineRealL2OfSqIntegrable g hg_meas hg2‖ ^ 2 =
      ∫ x : ℝ, (f x - g x) ^ 2 := by
  let Zf := wholeLineRealL2OfSqIntegrable f hf_meas hf2
  let Zg := wholeLineRealL2OfSqIntegrable g hg_meas hg2
  have hrep : (((Zf - Zg : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => f x - g x) := by
    filter_upwards [Lp.coeFn_sub Zf Zg,
      wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf2,
      wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg2]
      with x hsub hf hg
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hf, hg]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zf - Zg) (Zf - Zg) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zf, Zg, pow_two] using hinner.symm
 theorem wholeLineRealL2Section_cutoff_tendsto
    {F : ℝ → WholeLineBUC}
    (hF2 : ∀ s, Integrable (fun x : ℝ => F s |>.1 x ^ 2) volume)
    (s : ℝ) :
    Tendsto
      (fun n => wholeLineRealL2Section
        (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s)
      atTop
      (nhds (wholeLineRealL2Section
        (fun s x => F s |>.1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hint : Tendsto
      (fun n => ∫ x : ℝ,
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n x =>
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      (f := fun _x : ℝ => 0)
      (fun x : ℝ => (F s).1 x ^ 2)
      (fun n => by
        exact (((wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s)).sub
          (F s).1.continuous.aestronglyMeasurable).pow 2))
      (hF2 s)
      (fun n => Eventually.of_forall fun x => by
        change |(wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2| ≤
          (F s).1 x ^ 2
        rw [abs_sq]
        by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_mem hx]
          simpa using sq_nonneg ((F s).1 x)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_notMem hx]
          simp)
      (Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [wholeLineBUCSpatialCutoff_eventually_eq (F s) x]
          with n hn
        rw [hn, sub_self, zero_pow (by norm_num : 2 ≠ 0)])
    simpa only [integral_zero] using hdom
  have hsq : Tendsto
      (fun n => ‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2) atTop (nhds 0) := by
    have heq : ∀ n,
        ‖wholeLineRealL2Section
            (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
            (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
            (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
          wholeLineRealL2Section
            (fun s x => (F s).1 x)
            (fun s => (F s).1.continuous.aestronglyMeasurable)
            hF2 s‖ ^ 2 =
          ∫ x : ℝ,
            (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2 := by
      intro n
      exact wholeLineRealL2OfSqIntegrable_norm_sub_sq
        _ _ _ _ _ _
    exact hint.congr' (Eventually.of_forall fun n => (heq n).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hsqrt' : Tendsto
      (fun n => Real.sqrt (‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2)) atTop (nhds 0) := by
    have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  exact hsqrt'.congr' (Eventually.of_forall fun n => by
    rw [Real.sqrt_sq (norm_nonneg _)])
 theorem wholeLineRealL2Section_cutoff_continuousOn_Iio
    (n : ℕ) {F : ℝ → WholeLineBUC} {T : ℝ}
    (hF : ContinuousOn F (Set.Iio T)) :
    ContinuousOn (wholeLineRealL2Section
      (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
      (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
      (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)))
      (Set.Iio T) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hint : Tendsto
      (fun s => ∫ x : ℝ,
        (wholeLineBUCSpatialCutoff n (F s) x -
          wholeLineBUCSpatialCutoff n (F t) x) ^ 2)
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    apply squeeze_zero
    · intro s
      exact integral_nonneg fun _x => sq_nonneg _
    · intro s
      exact wholeLineBUCSpatialCutoff_sub_sq_integral_le n (F s) (F t)
    · have hdist : Tendsto (fun s => dist (F s) (F t))
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [dist_self] using
          ((hF t ht).dist (continuousWithinAt_const :
            ContinuousWithinAt (fun _s : ℝ => F t) (Set.Iio T) t))
      have hnorm : Tendsto (fun s => ‖F s - F t‖)
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [wholeLineBUC_norm_sub_eq_dist] using hdist
      have hsq : Tendsto (fun s => ‖F s - F t‖ ^ 2)
          (nhdsWithin t (Set.Iio T)) (nhds 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hnorm.pow 2
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul hsq : Tendsto
          (fun s => (2 * n : ℝ) * ‖F s - F t‖ ^ 2)
          (nhdsWithin t (Set.Iio T)) (nhds ((2 * n : ℝ) * 0)))
  have hsq : Tendsto
      (fun s => ‖wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) t‖ ^ 2)
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    simpa only [wholeLineRealL2Section_norm_sub_sq] using hint
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hsqrt' : Tendsto
      (fun s => Real.sqrt (‖wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) t‖ ^ 2))
      (nhdsWithin t (Set.Iio T)) (nhds 0) := by
    have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  exact hsqrt'.congr' (Eventually.of_forall fun s => by
    rw [Real.sqrt_sq (norm_nonneg _)])
/-- Local version for positive-lag Duhamel histories.  Continuity is needed
only before the terminal time; the terminal singular slice is not included
in the restricted measure. -/
theorem wholeLineRealL2Section_aestronglyMeasurableOn_Iio_of_continuousOn_buc
    {t : ℝ} {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) (volume.restrict (Set.Iio t)) := by
  let Z : ℝ → WholeLineRealL2 := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable) hF2
  let Zn : ℕ → ℝ → WholeLineRealL2 := fun n => wholeLineRealL2Section
    (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
    (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
    (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))
  have hmeas : ∀ n, AEStronglyMeasurable (Zn n)
      (volume.restrict (Set.Iio t)) := fun n =>
    (wholeLineRealL2Section_cutoff_continuousOn_Iio n hF).aestronglyMeasurable
      measurableSet_Iio
  have hlim : ∀ s, Tendsto (fun n => Zn n s) atTop (nhds (Z s)) := by
    intro s
    exact wholeLineRealL2Section_cutoff_tendsto hF2 s
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas
    (Eventually.of_forall hlim)
/-- Totalize a positive-lag `L²` history by zero at and after its terminal
time.  The result is globally strongly measurable, hence usable directly in
an interval integral. -/
theorem wholeLineRealL2Section_Iio_totalized_aestronglyMeasurable
    {t : ℝ} {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (fun s => if s < t then
        wholeLineRealL2Section
          (fun q x => (F q).1 x)
          (fun q => (F q).1.continuous.aestronglyMeasurable)
          hF2 s
        else 0) volume := by
  let Z : ℝ → WholeLineRealL2 := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable) hF2
  have hZIio : AEStronglyMeasurable Z (volume.restrict (Set.Iio t)) :=
    wholeLineRealL2Section_aestronglyMeasurableOn_Iio_of_continuousOn_buc hF hF2
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator Z) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hZIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> rfl)
/-- Interval-integrability of the totalized history from an explicit scalar
majorant. -/
theorem wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
    {t : ℝ} (ht : 0 ≤ t)
    {F : ℝ → WholeLineBUC} (hF : ContinuousOn F (Set.Iio t))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume)
    {q : ℝ → ℝ} (hq_int : IntervalIntegrable q volume 0 t)
    (hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s)
    (hmajor : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t →
      ‖wholeLineRealL2Section
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable)
        hF2 s‖ ≤ q s) :
    IntervalIntegrable
      (fun s => if s < t then
        wholeLineRealL2Section
          (fun q x => (F q).1 x)
          (fun q => (F q).1.continuous.aestronglyMeasurable)
          hF2 s
        else 0) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hq_int ⊢
  apply Integrable.mono' hq_int
  · exact (wholeLineRealL2Section_Iio_totalized_aestronglyMeasurable
      hF hF2).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    split_ifs with hst
    · exact hmajor s hs hst
    · simpa using hq_nonneg s hs
/-- A Bochner-integrable BUC history is jointly locally integrable after
spatial restriction to any finite-measure set.  This is the concrete
product-integrability input needed by the canonical `L²` Fubini bridge. -/
theorem wholeLineBUCHistory_local_prod_integrable
    {μ : Measure ℝ} [SFinite μ]
    {F : ℝ → WholeLineBUC}
    (hFmeas : AEStronglyMeasurable F μ)
    (hFnorm : Integrable (fun s => ‖F s‖) μ)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAfin : (volume : Measure ℝ) A < ⊤) :
    Integrable
      (fun z : ℝ × ℝ => A.indicator (F z.1).1 z.2)
      (μ.prod volume) := by
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  let raw : ℝ × ℝ → ℝ := fun z => (F z.1).1 z.2
  have hraw : AEStronglyMeasurable raw (μ.prod volume) := by
    have hamb : AEStronglyMeasurable
        (fun z : ℝ × ℝ => (F z.1).1) (μ.prod volume) :=
      wholeLineBUCSubmodule.subtypeL.continuous.comp_aestronglyMeasurable
        hFmeas.comp_fst
    exact continuous_eval.comp_aestronglyMeasurable
      (hamb.prodMk measurable_snd.aestronglyMeasurable)
  have hS : MeasurableSet S := hA.preimage measurable_snd
  have htarget : AEStronglyMeasurable
      (fun z : ℝ × ℝ => A.indicator (F z.1).1 z.2)
      (μ.prod volume) := by
    have hi := hraw.indicator hS
    refine hi.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z.2 ∈ A
    · simp [S, raw, hz]
    · simp [S, raw, hz]
  let oneA : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have honeA : Integrable oneA volume := by
    exact (integrableOn_const hAfin.ne).integrable_indicator hA
  have hmajor : Integrable
      (fun z : ℝ × ℝ => ‖F z.1‖ * oneA z.2)
      (μ.prod volume) := hFnorm.mul_prod honeA
  refine Integrable.mono' hmajor htarget ?_
  exact Eventually.of_forall fun z => by
    by_cases hz : z.2 ∈ A
    · simp only [Set.indicator_of_mem hz, oneA, Real.norm_eq_abs, mul_one]
      exact WholeLineBUC.abs_apply_le_norm (F z.1) z.2
    · simp [oneA, hz]
/-- The Bochner integral of a canonical square-integrable BUC history has
the expected pointwise representative.  Only BUC-history integrability and
slice `L²` membership are used; no global spatial `L¹` assumption appears. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history
    {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → WholeLineBUC}
    (hFmeas : AEStronglyMeasurable F
      (volume.restrict (Set.Ioc a b)))
    (hFnorm : Integrable (fun s => ‖F s‖)
      (volume.restrict (Set.Ioc a b)))
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume)
    (hZint : IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume a b) :
    ((((∫ s in a..b, wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, (F s).1 x) := by
  apply wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    hab hZint
  · exact Eventually.of_forall fun s =>
      wholeLineRealL2Section_coe_ae
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s
  · intro A hA hAfin
    exact wholeLineBUCHistory_local_prod_integrable
      hFmeas hFnorm A hA hAfin
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrtMulBUC_dist_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u v : WholeLineBUC) :
    dist (capWeightSqrtMulBUC eta R heta u)
        (capWeightSqrtMulBUC eta R heta v) ≤
      Real.exp (eta * R) * dist u v := by
  change dist
      (capWeightSqrtMulBUC eta R heta u).1
      (capWeightSqrtMulBUC eta R heta v).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |capWeightSqrt eta R x * u.1 x -
      capWeightSqrt eta R x * v.1 x| ≤ _
  rw [← mul_sub, abs_mul]
  have hpoint : |u.1 x - v.1 x| ≤ dist u v := by
    change dist (u.1 x) (v.1 x) ≤ dist u.1 v.1
    exact BoundedContinuousFunction.dist_coe_le_dist x
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    hpoint (abs_nonneg _) (Real.exp_pos _).le
theorem capWeightSqrtMulBUC_lipschitz
    (eta R : ℝ) (heta : 0 ≤ eta) :
    LipschitzWith (Real.toNNReal (Real.exp (eta * R)))
      (capWeightSqrtMulBUC eta R heta) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact capWeightSqrtMulBUC_dist_le eta R heta u v
theorem wholeLineBUCTranslate_lipschitz_prime
    (a : ℝ) :
    LipschitzWith 1 (wholeLineBUCTranslate a) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  simpa only [NNReal.coe_one, one_mul] using
    wholeLineBUCTranslate_dist_le_prime a u v
theorem wholeLineBUCPointwiseSub_dist_le
    (u₂ u₁ v₂ v₁ : WholeLineBUC) :
    dist (wholeLineBUCPointwiseSub u₂ u₁)
        (wholeLineBUCPointwiseSub v₂ v₁) ≤
      dist u₂ v₂ + dist u₁ v₁ := by
  change dist (wholeLineBUCPointwiseSub u₂ u₁).1
      (wholeLineBUCPointwiseSub v₂ v₁).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤ _
  calc
    |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤
        |u₂.1 x - v₂.1 x| + |u₁.1 x - v₁.1 x| := by
      rw [show (u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x) =
        (u₂.1 x - v₂.1 x) - (u₁.1 x - v₁.1 x) by ring]
      exact abs_sub _ _
    _ ≤ dist u₂ v₂ + dist u₁ v₁ := by
      apply add_le_add
      · change dist (u₂.1 x) (v₂.1 x) ≤ dist u₂.1 v₂.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
      · change dist (u₁.1 x) (v₁.1 x) ≤ dist u₁.1 v₁.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
theorem wholeLineBUCPointwiseSub_continuousOn
    {f g : ℝ → WholeLineBUC} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s => wholeLineBUCPointwiseSub (f s) (g s)) S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨δf, hδf, hfmod⟩ := (Metric.continuousWithinAt_iff.mp (hf s hs))
    (eps / 2) (by linarith)
  obtain ⟨δg, hδg, hgmod⟩ := (Metric.continuousWithinAt_iff.mp (hg s hs))
    (eps / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro y hyS hys
  have hfy := hfmod hyS (lt_of_lt_of_le hys (min_le_left _ _))
  have hgy := hgmod hyS (lt_of_lt_of_le hys (min_le_right _ _))
  exact lt_of_le_of_lt
    (wholeLineBUCPointwiseSub_dist_le (f y) (g y) (f s) (g s))
    (by linarith)
/-- Scalar heat convolution preserves pointwise differences of BUC inputs.
This is stated at the scalar operator level to avoid the duplicate additive
instances carried by the reducible BUC submodule abbreviation. -/
theorem capWeightedPicardChemotaxisBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    (capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t s).1 x =
      capWeightedPicardChemotaxisHistoryRaw
        p hM hT eta R c U₂ U₁ t s x := by
  rw [capWeightedPicardChemotaxisHistoryRaw_eq_gradientBUCIntegrand
    p hM hT U₂ U₁ hst x]
  simp only [capWeightedPicardChemotaxisBUCHistory,
    capWeightSqrtMulBUC_apply, wholeLineBUCTranslate_apply,
    Submodule.coe_smul_of_tower, BoundedContinuousFunction.coe_smul,
    wholeLineBUCPointwiseSub_apply, smul_eq_mul]
  ring
theorem capWeightedPicardReactionBUCHistory_apply_of_lt
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) (x : ℝ) :
    (capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t s).1 x =
      capWeightedPicardReactionHistoryRaw
        p hM hT eta R c U₂ U₁ t s x := by
  rw [capWeightedPicardReactionHistoryRaw_eq_valueBUCIntegrand
    p hM hT U₂ U₁ hst x]
  simp only [capWeightedPicardReactionBUCHistory,
    capWeightSqrtMulBUC_apply, wholeLineBUCTranslate_apply,
    wholeLineBUCPointwiseSub_apply]
theorem capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s))
      (Set.Iio t) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT U₂)
      (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
        p hM hT U₁)
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) :=
    by
      simpa only [Function.comp_def] using
        (wholeLineBUCTranslate_lipschitz_prime (c * t)).continuous.comp_continuousOn hsub
  have hsmul : ContinuousOn
      (fun s => (-p.χ) • wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) := htrans.const_smul (-p.χ)
  unfold capWeightedPicardChemotaxisBUCHistory
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn hsmul
theorem capWeightedPicardReactionBUCHistory_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  have hsub : ContinuousOn
      (fun s => wholeLineBUCPointwiseSub
        (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
        (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s))
      (Set.Iio t) :=
    wholeLineBUCPointwiseSub_continuousOn
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT U₂)
      (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
        p hM hT U₁)
  have htrans : ContinuousOn
      (fun s => wholeLineBUCTranslate (c * t)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s)
          (wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s)))
      (Set.Iio t) :=
    by
      simpa only [Function.comp_def] using
        (wholeLineBUCTranslate_lipschitz_prime (c * t)).continuous.comp_continuousOn hsub
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp_continuousOn htrans
theorem capWeightedPicardChemotaxisBUCHistoryIio_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  refine (capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) heta U₂ U₁).congr ?_
  intro s hs
  have hst : s < t := hs
  simp only [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]
theorem capWeightedPicardReactionBUCHistoryIio_continuousOn_Iio
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    ContinuousOn
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) (Set.Iio t) := by
  refine (capWeightedPicardReactionBUCHistory_continuousOn_Iio
    p hM hT (R := R) (c := c) heta U₂ U₁).congr ?_
  intro s hs
  have hst : s < t := hs
  simp only [capWeightedPicardReactionBUCHistoryIio, if_pos hst]
theorem capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    AEStronglyMeasurable
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) volume := by
  let F := capWeightedPicardChemotaxisBUCHistory
    p hM hT eta R c heta U₂ U₁ t
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio t)) :=
    (capWeightedPicardChemotaxisBUCHistory_continuousOn_Iio
      p hM hT heta U₂ U₁).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hst : s < t
    · simp [capWeightedPicardChemotaxisBUCHistoryIio, F, hst]
    · simp [capWeightedPicardChemotaxisBUCHistoryIio, F, hst])
theorem capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    AEStronglyMeasurable
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t) volume := by
  let F := capWeightedPicardReactionBUCHistory
    p hM hT eta R c heta U₂ U₁ t
  have hFIio : AEStronglyMeasurable F (volume.restrict (Set.Iio t)) :=
    (capWeightedPicardReactionBUCHistory_continuousOn_Iio
      p hM hT heta U₂ U₁).aestronglyMeasurable measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio t).indicator F) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hFIio
  exact hind.congr (Eventually.of_forall fun s => by
    simp only [Set.indicator_apply, Set.mem_Iio]
    by_cases hst : s < t
    · simp [capWeightedPicardReactionBUCHistoryIio, F, hst]
    · simp [capWeightedPicardReactionBUCHistoryIio, F, hst])
theorem capWeightSqrtMulBUC_norm_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u : WholeLineBUC) :
    ‖capWeightSqrtMulBUC eta R heta u‖ ≤
      Real.exp (eta * R) * ‖u‖ := by
  change ‖(capWeightSqrtMulBUC eta R heta u).1‖ ≤ _
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg u))).2
  intro x
  change |capWeightSqrt eta R x * u.1 x| ≤ Real.exp (eta * R) * ‖u‖
  rw [abs_mul]
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    (WholeLineBUC.abs_apply_le_norm u x)
    (abs_nonneg _) (Real.exp_pos _).le
theorem wholeLineBUCTranslate_norm_le_prime
    (a : ℝ) (u : WholeLineBUC) :
    ‖wholeLineBUCTranslate a u‖ ≤ ‖u‖ := by
  change ‖(wholeLineBUCTranslate a u).1‖ ≤ ‖u.1‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg u.1)).2
  intro x
  exact WholeLineBUC.abs_apply_le_norm u (x + a)
theorem wholeLineBUCPointwiseSub_norm_le_dist
    (u v : WholeLineBUC) :
    ‖wholeLineBUCPointwiseSub u v‖ ≤ dist u v := by
  change ‖(wholeLineBUCPointwiseSub u v).1‖ ≤ dist u.1 v.1
  apply (BoundedContinuousFunction.norm_le dist_nonneg).2
  intro x
  change |u.1 x - v.1 x| ≤ dist u.1 v.1
  exact BoundedContinuousFunction.dist_coe_le_dist
    (f := u.1) (g := v.1) (x : ℝ)
theorem capWeightedPicardChemotaxisBUCHistoryIio_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) :
    ‖capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖ ≤
      Real.exp (eta * R) * |p.χ| *
        ((2 / Real.sqrt (4 * Real.pi)) *
          (wholeLineCauchyFluxLip p M * dist U₂ U₁)) *
            (t - s) ^ (-(1 / 2 : ℝ)) := by
  let I₂ := wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t s
  let I₁ := wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t s
  have hdist : dist I₂ I₁ ≤
      ((2 / Real.sqrt (4 * Real.pi)) *
        (wholeLineCauchyFluxLip p M * dist U₂ U₁)) *
          (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    exact wholeLineCauchyGradientBUCIntegrand_sub_norm_le
      p hM hT U₂ U₁ hst
  rw [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]
  calc
    ‖capWeightedPicardChemotaxisBUCHistory
        p hM hT eta R c heta U₂ U₁ t s‖ ≤
        Real.exp (eta * R) *
          ‖(-p.χ) • wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ = Real.exp (eta * R) * |p.χ| *
          ‖wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      ring
    _ ≤ Real.exp (eta * R) * |p.χ| *
          ‖wholeLineBUCPointwiseSub I₂ I₁‖ := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime _ _
    _ ≤ Real.exp (eta * R) * |p.χ| * dist I₂ I₁ := by
      gcongr
      exact wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hdist
        (mul_nonneg (Real.exp_pos (eta * R)).le (abs_nonneg p.χ))
      exact le_of_le_of_eq h (by ring)
theorem capWeightedPicardReactionBUCHistoryIio_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) (hst : s < t) :
    ‖capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖ ≤
      Real.exp (eta * R) *
        ((1 + reactionLip p.α M) * dist U₂ U₁) := by
  let I₂ := wholeLineCauchyValueBUCIntegrand p hM hT U₂ t s
  let I₁ := wholeLineCauchyValueBUCIntegrand p hM hT U₁ t s
  have hdist : dist I₂ I₁ ≤
      (1 + reactionLip p.α M) * dist U₂ U₁ := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    exact wholeLineCauchyValueBUCIntegrand_sub_norm_le
      p hM hT U₂ U₁ hst.le
  rw [capWeightedPicardReactionBUCHistoryIio, if_pos hst]
  calc
    ‖capWeightedPicardReactionBUCHistory
        p hM hT eta R c heta U₂ U₁ t s‖ ≤
        Real.exp (eta * R) *
          ‖wholeLineBUCTranslate (c * t)
            (wholeLineBUCPointwiseSub I₂ I₁)‖ :=
      capWeightSqrtMulBUC_norm_le eta R heta _
    _ ≤ Real.exp (eta * R) *
          ‖wholeLineBUCPointwiseSub I₂ I₁‖ := by
      gcongr
      exact wholeLineBUCTranslate_norm_le_prime _ _
    _ ≤ Real.exp (eta * R) * dist I₂ I₁ := by
      gcongr
      exact wholeLineBUCPointwiseSub_norm_le_dist I₂ I₁
    _ ≤ _ := by
      gcongr
theorem capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedPicardChemotaxisBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2) volume := by
  intro s
  by_cases hst : s < t
  · rcases exists_canonical_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
      p hM heta heta_one (sub_pos.mpr hst) le_rfl (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, _hbound⟩
    refine hg2.congr (Eventually.of_forall fun x => ?_)
    change (capWeightedPicardChemotaxisHistoryRaw
      p hM hT eta R c U₂ U₁ t s x) ^ 2 =
        (capWeightedPicardChemotaxisBUCHistoryIio
          p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2
    rw [capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst,
      capWeightedPicardChemotaxisBUCHistory_apply_of_lt
        p hM hT heta U₂ U₁ hst x]
  · simp [capWeightedPicardChemotaxisBUCHistoryIio, hst]
theorem capWeightedPicardReactionBUCHistoryIio_sq_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedPicardReactionBUCHistoryIio
        p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2) volume := by
  intro s
  by_cases hst : s < t
  · rcases exists_canonical_capWeightedMovingHeat_truncatedReactionL2_le_kernel
      p hM heta (sub_pos.mpr hst) le_rfl (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, _hbound⟩
    refine hg2.congr (Eventually.of_forall fun x => ?_)
    change (capWeightedPicardReactionHistoryRaw
      p hM hT eta R c U₂ U₁ t s x) ^ 2 =
        (capWeightedPicardReactionBUCHistoryIio
          p hM hT eta R c heta U₂ U₁ t s).1 x ^ 2
    rw [capWeightedPicardReactionBUCHistoryIio, if_pos hst,
      capWeightedPicardReactionBUCHistory_apply_of_lt
        p hM hT heta U₂ U₁ hst x]
  · simp [capWeightedPicardReactionBUCHistoryIio, hst]
theorem capWeightedPicardChemotaxisL2History_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ q, q < t → 0 ≤ r q)
    (hclose : ∀ q, q < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2))
    (henergy : ∀ q, q < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2) ≤
          (r q) ^ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) t) (hst : s < t) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    ‖wholeLineRealL2Section
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable)
      hF2 s‖ ≤
        ((2 * capMildGrowthBound eta c T * eta *
              Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)) +
          capMildKernelInvSqrtConstant p M eta c T *
            (t - s) ^ (-(1 / 2 : ℝ))) * r s := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let g : ℝ → ℝ := capWeightedPicardChemotaxisHistoryRaw
    p hM hT eta R c U₂ U₁ t s
  rcases exists_canonical_capWeightedMovingHeatGradient_truncatedChemotaxisL2_le_kernel
      (T := T) p hM heta heta_one (sub_pos.mpr hst)
      (by linarith [hs.1, htT]) (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, hbound⟩
  let Z := wholeLineRealL2Section
    (fun q x => (F q).1 x)
    (fun q => (F q).1.continuous.aestronglyMeasurable)
    hF2
  have hfun : (fun x => (F s).1 x) = g := by
    funext x
    simp only [F, g, capWeightedPicardChemotaxisBUCHistoryIio,
      if_pos hst]
    exact capWeightedPicardChemotaxisBUCHistory_apply_of_lt
      p hM hT heta U₂ U₁ hst x
  have hZeq : Z s = wholeLineRealL2OfSqIntegrable g hgmeas hg2 := by
    apply Lp.ext
    filter_upwards [wholeLineRealL2Section_coe_ae
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s,
      wholeLineRealL2OfSqIntegrable_coe_ae g hgmeas hg2]
      with x hx hgx
    rw [hx, hgx]
    exact congrFun hfun x
  change ‖Z s‖ ≤ _
  rw [hZeq]
  exact hbound
theorem capWeightedPicardReactionL2History_norm_le
    (p : CMParams) {M T eta R c t s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (htT : t ≤ T)
    (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) {r : ℝ → ℝ}
    (hr : ∀ q, q < t → 0 ≤ r q)
    (hclose : ∀ q, q < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2))
    (henergy : ∀ q, q < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ q).1 (x + c * q) -
        (wholeLineBUCTrajectoryExtend hT U₁ q).1 (x + c * q)| ^ 2) ≤
          (r q) ^ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) t) (hst : s < t) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    ‖wholeLineRealL2Section
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable)
      hF2 s‖ ≤
        (2 * capMildGrowthBound eta c T *
          (1 + reactionLip p.α M)) * r s := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let g : ℝ → ℝ := capWeightedPicardReactionHistoryRaw
    p hM hT eta R c U₂ U₁ t s
  rcases exists_canonical_capWeightedMovingHeat_truncatedReactionL2_le_kernel
      (T := T) p hM heta (sub_pos.mpr hst)
      (by linarith [hs.1, htT]) (hr s hst)
      (wholeLineBUCTrajectoryExtend hT U₂ s)
      (wholeLineBUCTrajectoryExtend hT U₁ s)
      (hclose s hst) (henergy s hst) with ⟨hgmeas, hg2, hbound⟩
  let Z := wholeLineRealL2Section
    (fun q x => (F q).1 x)
    (fun q => (F q).1.continuous.aestronglyMeasurable)
    hF2
  have hfun : (fun x => (F s).1 x) = g := by
    funext x
    simp only [F, g, capWeightedPicardReactionBUCHistoryIio,
      if_pos hst]
    exact capWeightedPicardReactionBUCHistory_apply_of_lt
      p hM hT heta U₂ U₁ hst x
  have hZeq : Z s = wholeLineRealL2OfSqIntegrable g hgmeas hg2 := by
    apply Lp.ext
    filter_upwards [wholeLineRealL2Section_coe_ae
      (fun q x => (F q).1 x)
      (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s,
      wholeLineRealL2OfSqIntegrable_coe_ae g hgmeas hg2]
      with x hx hgx
    rw [hx, hgx]
    exact congrFun hfun x
  change ‖Z s‖ ≤ _
  rw [hZeq]
  exact hbound
/-- The terminal-zero cap-weighted chemotaxis history is Bochner integrable
in `BUC(ℝ)` on every positive time window.  The only singularity is the
integrable heat-gradient factor `(t-s)⁻¹ᐟ²`. -/
theorem capWeightedPicardChemotaxisBUCHistoryIio_norm_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    Integrable (fun s => ‖capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  let C : ℝ := Real.exp (eta * R) * |p.χ| *
    ((2 / Real.sqrt (4 * Real.pi)) *
      (wholeLineCauchyFluxLip p M * dist U₂ U₁))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (mul_nonneg
        (div_nonneg (by norm_num)
          (Real.sqrt_pos.2 (by positivity)).le)
        (mul_nonneg (wholeLineCauchyFluxLip_nonneg p hM) dist_nonneg))
  have hdomII : IntervalIntegrable
      (fun s : ℝ => C * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half t).const_mul C
  have hdom : Integrable
      (fun s : ℝ => C * (t - s) ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
      p hM hT heta U₂ U₁).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases hst : s < t
  · simpa only [C, mul_assoc] using
      capWeightedPicardChemotaxisBUCHistoryIio_norm_le
        p hM hT heta U₂ U₁ hst
  · have hse : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    simp [capWeightedPicardChemotaxisBUCHistoryIio]
/-- The terminal-zero cap-weighted reaction history is Bochner integrable
in `BUC(ℝ)` on every positive time window. -/
theorem capWeightedPicardReactionBUCHistoryIio_norm_integrable
    (p : CMParams) {M T eta R c t : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (U₂ U₁ : WholeLineBUCTrajectory T) :
    Integrable (fun s => ‖capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t s‖)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  let C : ℝ := Real.exp (eta * R) *
    ((1 + reactionLip p.α M) * dist U₂ U₁)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg
        (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM)) dist_nonneg)
  have hdomII : IntervalIntegrable (fun _s : ℝ => C) volume 0 t :=
    intervalIntegrable_const
  have hdom : Integrable (fun _s : ℝ => C)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hdomII
  refine Integrable.mono' hdom
    ((capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
      p hM hT heta U₂ U₁).norm.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases hst : s < t
  · simpa only [C] using
      capWeightedPicardReactionBUCHistoryIio_norm_le
        p hM hT heta U₂ U₁ hst
  · have hse : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    simp [capWeightedPicardReactionBUCHistoryIio, C, hC]
/-- A Banach-valued history which is strongly measurable strictly before its
terminal time and dominated by the heat-gradient singularity is Bochner
interval integrable.  The endpoint value is irrelevant. -/
theorem intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t A : ℝ} {Z : ℝ → E}
    (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hZmeas : AEStronglyMeasurable Z
      (volume.restrict (Set.Iio t)))
    (hZnorm : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖Z s‖ ≤ A * (t - s) ^ (-(1 / 2 : ℝ))) :
    IntervalIntegrable Z volume 0 t := by
  have hdomII : IntervalIntegrable
      (fun s : ℝ => A * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
    (Chemotaxis.IntervalGradDuhamelBound.intervalIntegrable_sub_rpow_neg_half
      t).const_mul A
  have hdom : IntegrableOn
      (fun s : ℝ => A * (t - s) ^ (-(1 / 2 : ℝ)))
      (Set.Ico (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht).1 hdomII
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ht]
  refine ⟨hZmeas.mono_set Set.Ico_subset_Iio_self, ?_⟩
  exact hdom.2.mono_enorm (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hnorm := hZnorm s hs
    have hg : 0 ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg] using hnorm)
/-- Constant-majorant companion to the preceding terminal-time lemma. -/
theorem intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t A : ℝ} {Z : ℝ → E}
    (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hZmeas : AEStronglyMeasurable Z
      (volume.restrict (Set.Iio t)))
    (hZnorm : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖Z s‖ ≤ A) :
    IntervalIntegrable Z volume 0 t := by
  have hdomII : IntervalIntegrable (fun _s : ℝ => A) volume 0 t :=
    intervalIntegrable_const
  have hdom : IntegrableOn (fun _s : ℝ => A)
      (Set.Ico (0 : ℝ) t) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht).1 hdomII
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ht]
  refine ⟨hZmeas.mono_set Set.Ico_subset_Iio_self, ?_⟩
  exact hdom.2.mono_enorm (by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hnorm := hZnorm s hs
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hnorm)
/-- The canonical cap-weighted chemotaxis history is Bochner interval
integrable whenever the input trajectory difference stays in one fixed
cap-energy ball. -/
theorem capWeightedPicardChemotaxisL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume 0 t := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  let C0 : ℝ := 2 * capMildGrowthBound eta c T * eta *
    Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)
  let C1 : ℝ := capMildKernelInvSqrtConstant p M eta c T
  let q : ℝ → ℝ := fun s =>
    (C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) * B
  have hC0 : 0 ≤ C0 := by
    dsimp [C0, capMildGrowthBound]
    unfold capWeightedChemotaxisOperatorSquareConstant
      capWeightedFluxSquareConstant
    positivity
  have hC1 : 0 ≤ C1 :=
    capMildKernelInvSqrtConstant_nonneg p hM heta hT c
  have hq_int : IntervalIntegrable q volume 0 t := by
    dsimp only [q]
    exact (intervalIntegrable_const_add_mul_invSqrt_sub
      (t := t) (C0 := C0) (C1 := C1)).mul_const B
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s := by
    intro s hs
    exact mul_nonneg
      (add_nonneg hC0
        (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))) hB
  have htot : IntervalIntegrable
      (fun s => if s < t then Z s else 0) volume 0 t := by
    apply wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
      ht
      (capWeightedPicardChemotaxisBUCHistoryIio_continuousOn_Iio
        p hM hT heta U₂ U₁)
      hF2 hq_int hq_nonneg
    intro s hs hst
    have hnorm := capWeightedPicardChemotaxisL2History_norm_le
      p hM hT htT heta heta_one U₂ U₁ hr hclose henergy hs hst
    have hcoef : 0 ≤ C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ)) :=
      add_nonneg hC0
        (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
    simpa only [Z, F, hF2, q, C0, C1] using
      hnorm.trans (mul_le_mul_of_nonneg_left (hrB s hs hst) hcoef)
  change IntervalIntegrable Z volume 0 t
  refine IntervalIntegrable.congr ?_ htot
  intro s hs
  rw [Set.uIoc_of_le ht] at hs
  by_cases hst : s < t
  · simp [hst]
  · have hFs : F s = 0 := by
      simp [F, capWeightedPicardChemotaxisBUCHistoryIio, hst]
    have hZs : Z s = 0 := by
      apply Lp.ext
      filter_upwards [wholeLineRealL2Section_coe_ae
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s]
        with x hx
      rw [hx]
      simp [hFs]
    simp [hst, hZs]
/-- The canonical cap-weighted reaction history is Bochner interval
integrable under the same fixed cap-energy bound. -/
theorem capWeightedPicardReactionL2History_intervalIntegrable_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    IntervalIntegrable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume 0 t := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  let C : ℝ := 2 * capMildGrowthBound eta c T *
    (1 + reactionLip p.α M)
  let q : ℝ → ℝ := fun _s => C * B
  have hC : 0 ≤ C := by
    dsimp [C, capMildGrowthBound]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM))
  have hq_int : IntervalIntegrable q volume 0 t :=
    intervalIntegrable_const
  have hq_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ q s := by
    intro _s _hs
    exact mul_nonneg hC hB
  have htot : IntervalIntegrable
      (fun s => if s < t then Z s else 0) volume 0 t := by
    apply wholeLineRealL2Section_Iio_totalized_intervalIntegrable_of_majorant
      ht
      (capWeightedPicardReactionBUCHistoryIio_continuousOn_Iio
        p hM hT heta U₂ U₁)
      hF2 hq_int hq_nonneg
    intro s hs hst
    have hnorm := capWeightedPicardReactionL2History_norm_le
      p hM hT htT heta U₂ U₁ hr hclose henergy hs hst
    simpa only [Z, F, hF2, q, C] using
      hnorm.trans (mul_le_mul_of_nonneg_left (hrB s hs hst) hC)
  change IntervalIntegrable Z volume 0 t
  refine IntervalIntegrable.congr ?_ htot
  intro s hs
  rw [Set.uIoc_of_le ht] at hs
  by_cases hst : s < t
  · simp [hst]
  · have hFs : F s = 0 := by
      simp [F, capWeightedPicardReactionBUCHistoryIio, hst]
    have hZs : Z s = 0 := by
      apply Lp.ext
      filter_upwards [wholeLineRealL2Section_coe_ae
        (fun q x => (F q).1 x)
        (fun q => (F q).1.continuous.aestronglyMeasurable) hF2 s]
        with x hx
      rw [hx]
      simp [hFs]
    simp [hst, hZs]
/-- The Bochner integral of the canonical chemotaxis history realizes the
actual cap-weighted moving-frame difference of the two BUC Duhamel legs. -/
theorem capWeightedPicardChemotaxisL2History_integral_rep_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (heta_one : eta < 1) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardChemotaxisBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
      p hM hT heta heta_one U₂ U₁ hr hclose henergy
    let Z := wholeLineRealL2Section
      (fun s x => (F s).1 x)
      (fun s => (F s).1.continuous.aestronglyMeasurable)
      hF2
    ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x =>
        capWeightSqrt eta R x * (-p.χ) *
          ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ t).1
              (x + c * t) -
            (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ t).1
              (x + c * t))) := by
  dsimp only
  let F := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  have hZint : IntervalIntegrable Z volume 0 t := by
    simpa only [Z, F, hF2] using
      capWeightedPicardChemotaxisL2History_intervalIntegrable_of_uniform_cap
        p hM hT ht htT heta heta_one hB U₂ U₁
          hr hclose henergy hrB
  have hFub : ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, (F s).1 x) := by
    apply wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history ht
    · exact (capWeightedPicardChemotaxisBUCHistoryIio_aestronglyMeasurable
        p hM hT heta U₂ U₁).restrict
    · exact capWeightedPicardChemotaxisBUCHistoryIio_norm_integrable
        p hM hT ht heta U₂ U₁
    · exact hZint
  refine hFub.trans (Eventually.of_forall fun x => ?_)
  let I₂ := wholeLineCauchyGradientBUCIntegrand p hM hT U₂ t
  let I₁ := wholeLineCauchyGradientBUCIntegrand p hM hT U₁ t
  let A : ℝ := (2 / Real.sqrt (4 * Real.pi)) *
    (M ^ p.m * M ^ p.γ)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI₂ : IntervalIntegrable
      (fun s => (I₂ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
          p hM hT U₂)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₂ s).1 (x + c * t)‖ ≤ ‖I₂ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₂ s) (x + c * t)
        _ ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) := by
          simpa only [I₂, A] using
            wholeLineCauchyGradientBUCIntegrand_norm_le
              p hM hT U₂ hs.2
  have hI₁ : IntervalIntegrable
      (fun s => (I₁ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_sub_rpow_neg_half
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyGradientBUCIntegrand_continuousOn_Iio
          p hM hT U₁)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₁ s).1 (x + c * t)‖ ≤ ‖I₁ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₁ s) (x + c * t)
        _ ≤ A * (t - s) ^ (-(1 / 2 : ℝ)) := by
          simpa only [I₁, A] using
            wholeLineCauchyGradientBUCIntegrand_norm_le
              p hM hT U₁ hs.2
  calc
    (∫ s in (0 : ℝ)..t, (F s).1 x) =
        ∫ s in (0 : ℝ)..t,
          (capWeightSqrt eta R x * (-p.χ)) *
            ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      rw [Set.uIoc_of_le ht] at hs
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      simp only [F, capWeightedPicardChemotaxisBUCHistoryIio, if_pos hst]
      rw [capWeightedPicardChemotaxisBUCHistory_apply_of_lt
          p hM hT heta U₂ U₁ hst x,
        capWeightedPicardChemotaxisHistoryRaw_eq_gradientBUCIntegrand
          p hM hT U₂ U₁ hst x]
    _ = (capWeightSqrt eta R x * (-p.χ)) *
        (∫ s in (0 : ℝ)..t,
          ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ t).1
            (x + c * t) -
          (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ t).1
            (x + c * t)) := by
      rw [intervalIntegral.integral_sub hI₂ hI₁,
        wholeLineCauchyGradientDuhamelBUC_apply p hM hT U₂ ht,
        wholeLineCauchyGradientDuhamelBUC_apply p hM hT U₁ ht]
/-- The canonical reaction history has the parallel exact Duhamel
representative. -/
theorem capWeightedPicardReactionL2History_integral_rep_of_uniform_cap
    (p : CMParams) {M T eta R c t B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (U₂ U₁ : WholeLineBUCTrajectory T)
    (hr : ∀ s, s < t → 0 ≤ r s)
    (hclose : ∀ s, s < t → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < t → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → r s ≤ B) :
    let F := capWeightedPicardReactionBUCHistoryIio
      p hM hT eta R c heta U₂ U₁ t
    let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
      p hM hT heta U₂ U₁ hr hclose henergy
    let Z := wholeLineRealL2Section
      (fun s x => (F s).1 x)
      (fun s => (F s).1.continuous.aestronglyMeasurable)
      hF2
    ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ t).1
              (x + c * t) -
            (wholeLineCauchyValueDuhamelBUC p hM hT U₁ t).1
              (x + c * t))) := by
  dsimp only
  let F := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ t
  let hF2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let Z := wholeLineRealL2Section
    (fun s x => (F s).1 x)
    (fun s => (F s).1.continuous.aestronglyMeasurable)
    hF2
  have hZint : IntervalIntegrable Z volume 0 t := by
    simpa only [Z, F, hF2] using
      capWeightedPicardReactionL2History_intervalIntegrable_of_uniform_cap
        p hM hT ht htT heta hB U₂ U₁ hr hclose henergy hrB
  have hFub : ((((∫ s in (0 : ℝ)..t, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in (0 : ℝ)..t, (F s).1 x) := by
    apply wholeLineRealL2_intervalIntegral_coe_ae_of_buc_history ht
    · exact (capWeightedPicardReactionBUCHistoryIio_aestronglyMeasurable
        p hM hT heta U₂ U₁).restrict
    · exact capWeightedPicardReactionBUCHistoryIio_norm_integrable
        p hM hT ht heta U₂ U₁
    · exact hZint
  refine hFub.trans (Eventually.of_forall fun x => ?_)
  let I₂ := wholeLineCauchyValueBUCIntegrand p hM hT U₂ t
  let I₁ := wholeLineCauchyValueBUCIntegrand p hM hT U₁ t
  let A : ℝ := M + M * (1 + M ^ p.α)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI₂ : IntervalIntegrable
      (fun s => (I₂ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
          p hM hT U₂)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₂ s).1 (x + c * t)‖ ≤ ‖I₂ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₂ s) (x + c * t)
        _ ≤ A := by
          simpa only [I₂, A] using
            wholeLineCauchyValueBUCIntegrand_norm_le
              p hM hT U₂ hs.2.le
  have hI₁ : IntervalIntegrable
      (fun s => (I₁ s).1 (x + c * t)) volume 0 t := by
    apply intervalIntegrable_of_aestronglyMeasurableOn_Iio_of_norm_le_const
      ht hA
    · exact ((wholeLineBUCEvalCLM (x + c * t)).continuous.comp_continuousOn
        (wholeLineCauchyValueBUCIntegrand_continuousOn_Iio
          p hM hT U₁)).aestronglyMeasurable measurableSet_Iio
    · intro s hs
      calc
        ‖(I₁ s).1 (x + c * t)‖ ≤ ‖I₁ s‖ := by
          simpa only [Real.norm_eq_abs] using
            WholeLineBUC.abs_apply_le_norm (I₁ s) (x + c * t)
        _ ≤ A := by
          simpa only [I₁, A] using
            wholeLineCauchyValueBUCIntegrand_norm_le
              p hM hT U₁ hs.2.le
  calc
    (∫ s in (0 : ℝ)..t, (F s).1 x) =
        ∫ s in (0 : ℝ)..t,
          capWeightSqrt eta R x *
            ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      rw [Set.uIoc_of_le ht] at hs
      have hst : s < t := lt_of_le_of_ne hs.2 hne
      simp only [F, capWeightedPicardReactionBUCHistoryIio, if_pos hst]
      rw [capWeightedPicardReactionBUCHistory_apply_of_lt
          p hM hT heta U₂ U₁ hst x,
        capWeightedPicardReactionHistoryRaw_eq_valueBUCIntegrand
          p hM hT U₂ U₁ hst x]
    _ = capWeightSqrt eta R x *
        (∫ s in (0 : ℝ)..t,
          ((I₂ s).1 (x + c * t) - (I₁ s).1 (x + c * t))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = capWeightSqrt eta R x *
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ t).1
            (x + c * t) -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ t).1
            (x + c * t)) := by
      rw [intervalIntegral.integral_sub hI₂ hI₁,
        wholeLineCauchyValueDuhamelBUC_apply p hM hT U₂ ht,
        wholeLineCauchyValueDuhamelBUC_apply p hM hT U₁ ht]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta R c B₀ B : ℝ} {r : ℝ → ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (u₀₂ u₀₁ : WholeLineBUC) (U₂ U₁ : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (hr : ∀ s, s < z.1 → 0 ≤ r s)
    (hr_closed : ∀ s ∈ Set.Icc (0 : ℝ) z.1, 0 ≤ r s)
    (hr_int : IntervalIntegrable r volume 0 z.1)
    (hkr_int : IntervalIntegrable
      (fun s : ℝ => (z.1 - s) ^ (-(1 / 2 : ℝ)) * r s)
      volume 0 z.1)
    (hclose : ∀ s, s < z.1 → Integrable (fun x => capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2))
    (henergy : ∀ s, s < z.1 → (∫ x : ℝ, capWeight eta R x *
      |(wholeLineBUCTrajectoryExtend hT U₂ s).1 (x + c * s) -
        (wholeLineBUCTrajectoryExtend hT U₁ s).1 (x + c * s)| ^ 2) ≤
          (r s) ^ 2)
    (hrB : ∀ s ∈ Set.Icc (0 : ℝ) z.1, s < z.1 → r s ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildMap p hM hT u₀₂ U₂ z).1
              (x + c * z.1) -
            (wholeLineCauchyBUCMildMap p hM hT u₀₁ U₁ z).1
              (x + c * z.1))) ∧
      ‖Z‖ ≤ 2 * capMildGrowthBound eta c T * B₀ +
        ∫ s in (0 : ℝ)..z.1,
          (capMildKernelConstant p M eta c T +
            capMildKernelInvSqrtConstant p M eta c T *
              (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s := by
  let FG := capWeightedPicardChemotaxisBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ z.1
  let hFG2 := capWeightedPicardChemotaxisBUCHistoryIio_sq_integrable
    p hM hT heta heta_one U₂ U₁ hr hclose henergy
  let ZG := wholeLineRealL2Section
    (fun s x => (FG s).1 x)
    (fun s => (FG s).1.continuous.aestronglyMeasurable)
    hFG2
  let FR := capWeightedPicardReactionBUCHistoryIio
    p hM hT eta R c heta U₂ U₁ z.1
  let hFR2 := capWeightedPicardReactionBUCHistoryIio_sq_integrable
    p hM hT heta U₂ U₁ hr hclose henergy
  let ZR := wholeLineRealL2Section
    (fun s x => (FR s).1 x)
    (fun s => (FR s).1.continuous.aestronglyMeasurable)
    hFR2
  let CG0 : ℝ := 2 * capMildGrowthBound eta c T * eta *
    Real.sqrt (capWeightedChemotaxisOperatorSquareConstant p M eta)
  let CR0 : ℝ := 2 * capMildGrowthBound eta c T *
    (1 + reactionLip p.α M)
  let C1 : ℝ := capMildKernelInvSqrtConstant p M eta c T
  let gG : ℝ → ℝ := fun s =>
    (CG0 + C1 * (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s
  let gR : ℝ → ℝ := fun s => CR0 * r s
  have hCG0 : 0 ≤ CG0 := by
    dsimp [CG0, capMildGrowthBound]
    unfold capWeightedChemotaxisOperatorSquareConstant
      capWeightedFluxSquareConstant
    positivity
  have hCR0 : 0 ≤ CR0 := by
    dsimp [CR0, capMildGrowthBound]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (add_nonneg zero_le_one (reactionLip_nonneg p.hα hM))
  have hC1 : 0 ≤ C1 :=
    capMildKernelInvSqrtConstant_nonneg p hM heta hT c
  have hZGint : IntervalIntegrable ZG volume 0 z.1 := by
    simpa only [ZG, FG, hFG2] using
      capWeightedPicardChemotaxisL2History_intervalIntegrable_of_uniform_cap
        p hM hT hz.le z.2.2 heta heta_one hB U₂ U₁
          hr hclose henergy hrB
  have hZRint : IntervalIntegrable ZR volume 0 z.1 := by
    simpa only [ZR, FR, hFR2] using
      capWeightedPicardReactionL2History_intervalIntegrable_of_uniform_cap
        p hM hT hz.le z.2.2 heta hB U₂ U₁
          hr hclose henergy hrB
  have hgGint : IntervalIntegrable gG volume 0 z.1 := by
    have h0 := hr_int.const_mul CG0
    have h1 := hkr_int.const_mul C1
    rw [show gG = fun s : ℝ => CG0 * r s +
        C1 * ((z.1 - s) ^ (-(1 / 2 : ℝ)) * r s) by
      funext s
      dsimp only [gG]
      ring]
    exact h0.add h1
  have hgRint : IntervalIntegrable gR volume 0 z.1 := by
    simpa only [gR] using hr_int.const_mul CR0
  have hZG : ∀ s ∈ Set.Icc (0 : ℝ) z.1, ‖ZG s‖ ≤ gG s := by
    intro s hs
    by_cases hst : s < z.1
    · have hnorm := capWeightedPicardChemotaxisL2History_norm_le
        p hM hT z.2.2 heta heta_one U₂ U₁
          hr hclose henergy hs hst
      simpa only [ZG, FG, hFG2, gG, CG0, C1] using hnorm
    · have hFs : FG s = 0 := by
        simp [FG, capWeightedPicardChemotaxisBUCHistoryIio, hst]
      have hZs : ZG s = 0 := by
        apply Lp.ext
        filter_upwards [wholeLineRealL2Section_coe_ae
          (fun q x => (FG q).1 x)
          (fun q => (FG q).1.continuous.aestronglyMeasurable) hFG2 s]
          with x hx
        rw [hx]
        simp [hFs]
      rw [hZs, norm_zero]
      exact mul_nonneg
        (add_nonneg hCG0
          (mul_nonneg hC1 (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)))
        (hr_closed s hs)
  have hZR : ∀ s ∈ Set.Icc (0 : ℝ) z.1, ‖ZR s‖ ≤ gR s := by
    intro s hs
    by_cases hst : s < z.1
    · have hnorm := capWeightedPicardReactionL2History_norm_le
        p hM hT z.2.2 heta U₂ U₁ hr hclose henergy hs hst
      simpa only [ZR, FR, hFR2, gR, CR0] using hnorm
    · have hFs : FR s = 0 := by
        simp [FR, capWeightedPicardReactionBUCHistoryIio, hst]
      have hZs : ZR s = 0 := by
        apply Lp.ext
        filter_upwards [wholeLineRealL2Section_coe_ae
          (fun q x => (FR q).1 x)
          (fun q => (FR q).1.continuous.aestronglyMeasurable) hFR2 s]
          with x hx
        rw [hx]
        simp [hFs]
      rw [hZs, norm_zero]
      exact mul_nonneg hCR0 (hr_closed s hs)
  have hZGrep : (((∫ s in (0 : ℝ)..z.1, ZG s) : WholeLineRealL2) :
      ℝ → ℝ) =ᵐ[volume] fun x =>
      capWeightSqrt eta R x * (-p.χ) *
        ((wholeLineCauchyGradientDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyGradientDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1)) := by
    simpa only [ZG, FG, hFG2] using
      capWeightedPicardChemotaxisL2History_integral_rep_of_uniform_cap
        p hM hT hz.le z.2.2 heta heta_one hB U₂ U₁
          hr hclose henergy hrB
  have hZRrep : (((∫ s in (0 : ℝ)..z.1, ZR s) : WholeLineRealL2) :
      ℝ → ℝ) =ᵐ[volume] fun x =>
      capWeightSqrt eta R x *
        ((wholeLineCauchyValueDuhamelBUC p hM hT U₂ z.1).1
            (x + c * z.1) -
          (wholeLineCauchyValueDuhamelBUC p hM hT U₁ z.1).1
            (x + c * z.1)) := by
    simpa only [ZR, FR, hFR2] using
      capWeightedPicardReactionL2History_integral_rep_of_uniform_cap
        p hM hT hz.le z.2.2 heta hB U₂ U₁
          hr hclose henergy hrB
  rcases exists_capWeighted_coMoving_bucMildMap_differenceL2_of_history
      p hM heta hT hB₀ R u₀₂ u₀₁ U₂ U₁ z hz
      hdata_meas hdata_cap hdata_energy ZG ZR gG gR
      hZGint hZRint hgGint hgRint hZG hZR hZGrep hZRrep with
    ⟨Z, hZrep, hZbound⟩
  refine ⟨Z, hZrep, hZbound.trans_eq ?_⟩
  congr 1
  apply intervalIntegral.integral_congr
  intro s _hs
  dsimp only [gG, gR, CG0, CR0, C1, capMildKernelConstant]
  ring
