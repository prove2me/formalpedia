-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyGlobal_uniformCoMovingLeftEquilibriumConvergence_chi_neg_natural
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:01:07.333112+00:00
-- url     : https://prove2.me/submissions/89a39ae3-b9bf-42aa-9023-23243efef874

import Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
import Definitions.hex_38.hex_3f.Def_Chemotaxis_Paper1_WholeLineCauchyLeftTailTransfer
import Definitions.hex_a8.hex_8d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiNegKPPFloorNatural
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Definitions.hex_b2.hex_ac.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCoMovingComparisonNatural
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_36.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Definitions.hex_14.hex_76.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradient
import Definitions.hex_b4.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientGlobal
import Definitions.hex_4d.hex_f3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_bb.hex_c3.Thm_Chemotaxis_Paper1_exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
import Theorems.hex_73.hex_1c.Thm_Chemotaxis_Paper1_exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
import Theorems.hex_79.hex_e0.Thm_Chemotaxis_Paper1_exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
import Theorems.hex_a4.hex_0f.Thm_Chemotaxis_Paper1_exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave
import Theorems.hex_03.hex_ef.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_buffered_nonpositive_resolver_reaction_subsolution
import Theorems.hex_59.hex_79.Thm_Chemotaxis_Paper1_waveStaticNaturalData_of_wave
import Theorems.hex_fc.hex_ea.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
import Theorems.hex_7c.hex_b2.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_natural
import Theorems.hex_c5.hex_bc.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
import Theorems.hex_e1.hex_d3.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_natural
import Theorems.hex_57.hex_01.Thm_Chemotaxis_Paper1_wholeLineTranslatedProfileTrajectoryFrom_isFixedPt

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
noncomputable section
theorem heatSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y + g y) x =
    heatSemigroup t f x + heatSemigroup t g x := by
  simpa [heatSemigroup, mul_add] using MeasureTheory.integral_add hf hg
theorem modifiedSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y + g y) x =
    modifiedSemigroup t f x + modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_add x hf hg]
  ring
theorem modifiedSemigroup_add_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y + g y) x =
      modifiedSemigroup t f x + modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_add x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
theorem modifiedSemigroup_const_mul (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    modifiedSemigroup t (fun y => a * f y) x =
    a * modifiedSemigroup t f x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_const_mul]
  ring
theorem heatSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y - g y) x =
    heatSemigroup t f x - heatSemigroup t g x := by
  simpa [heatSemigroup, mul_sub] using MeasureTheory.integral_sub hf hg
theorem modifiedSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y - g y) x =
    modifiedSemigroup t f x - modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_sub x hf hg]
  ring
theorem modifiedSemigroup_sub_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y - g y) x =
      modifiedSemigroup t f x - modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_sub x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
end
end Chemotaxis.PDE
end

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
lemma kappa_nonneg_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    0 ≤ kappa c := by
  rcases lt_or_eq_of_le hc with h | h
  · exact (kappa_pos_of_two_lt h).le
  · subst h; simp [kappa]; norm_num
lemma cStarStar_ge_two (p : CMParams) :
    2 ≤ cStarStar p := by
  unfold cStarStar
  set a : ℝ := |p.χ| ^ (1 / 6 : ℝ)
  have ha : 0 ≤ a := by positivity
  have hpos : 0 < 1 + a := by linarith
  have hmul : 2 * (1 + a) ≤ (1 + a + 1 / (1 + a)) * (1 + a) := by
    field_simp [ne_of_gt hpos]
    nlinarith [sq_nonneg a]
  exact le_of_mul_le_mul_right hmul hpos
end
end Chemotaxis.Paper1
end

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace Chemotaxis.GagliardoNirenberg
open Real
/-- Cauchy-Schwarz for interval integrals, squared form. -/
theorem sq_integral_abs_mul_le
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    (∫ y in (0 : ℝ)..L, |f y * g y|) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set A := ∫ y in (0 : ℝ)..L, f y ^ 2 with hA_def
  set B := ∫ y in (0 : ℝ)..L, |f y * g y| with hB_def
  set C := ∫ y in (0 : ℝ)..L, g y ^ 2 with hC_def
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  -- Discriminant trick: 0 <= ∫(|f| - t|g|)^2 = A - 2tB + t^2C.
  suffices hdisc : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C by
    by_cases hC_pos : 0 < C
    · have h := hdisc (B / C)
      nlinarith [sq_nonneg (B - B / C * C), div_mul_cancel₀ B (ne_of_gt hC_pos)]
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_nn
      rw [hC0, mul_zero]
      suffices hB0 : B = 0 by rw [hB0]; simp
      by_contra hBne
      have hBp : 0 < B := hB_nn.lt_of_ne' hBne
      have h := hdisc ((A + 1) / (2 * B))
      have h2B_ne : (2 : ℝ) * B ≠ 0 := by positivity
      nlinarith [div_mul_cancel₀ (A + 1) h2B_ne]
  intro t
  have heq : ∀ y, (|f y| - t * |g y|) ^ 2 =
      f y ^ 2 - 2 * t * (|f y| * |g y|) + t ^ 2 * g y ^ 2 := by
    intro y
    nlinarith [sq_abs (f y), sq_abs (g y), sq_nonneg (|f y| - t * |g y|)]
  have habs_eq : ∀ y, |f y| * |g y| = |f y * g y| := fun y => (abs_mul _ _).symm
  have h_integrand_eq : ∀ y,
      (|f y| - t * |g y|) ^ 2 =
        f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) := by
    intro y
    rw [heq, habs_eq]
    ring
  have h_int_sq : IntervalIntegrable (fun y => (|f y| - t * |g y|) ^ 2) volume 0 L :=
    (hf_sq.add ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2)))).congr
      (fun y _ => (h_integrand_eq y).symm)
  have h_nn : (0 : ℝ) ≤ ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg (|f u| - t * |g u|))
  have h_val : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
      A - 2 * t * B + t ^ 2 * C := by
    have hcongr : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
        ∫ y in (0 : ℝ)..L,
          (f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2)) :=
      intervalIntegral.integral_congr (fun y _ => h_integrand_eq y)
    rw [hcongr, intervalIntegral.integral_add hf_sq
      ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (-(2 * t))) (hg_sq.const_mul (t ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith
/-- Cauchy-Schwarz for interval integrals in square-root form. -/
theorem integral_abs_mul_le_sqrt
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    ∫ y in (0 : ℝ)..L, |f y * g y| ≤
      sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set B := ∫ y in (0 : ℝ)..L, |f y * g y|
  set R := sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
    sqrt (∫ y in (0 : ℝ)..L, g y ^ 2)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hR_nn : 0 ≤ R := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hsq := sq_integral_abs_mul_le hL hf_sq hg_sq hfg
  have hR_sq : R ^ 2 =
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
    simp only [R, mul_pow,
      sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _))]
  have : B ^ 2 ≤ R ^ 2 := by linarith
  exact le_of_sq_le_sq this hR_nn
theorem agmon_inequality_interval
    {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ}
    (_hf_cont : ContinuousOn f (Icc 0 L))
    (hf_deriv : ∀ x ∈ Icc 0 L, HasDerivAt f (f' x) x)
    (_hf'_int : IntervalIntegrable f' volume 0 L)
    (hf_sq_int : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hf'_sq_int : IntervalIntegrable (fun y => f' y ^ 2) volume 0 L)
    (hff'_int : IntervalIntegrable (fun y => f y * f' y) volume 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x ^ 2 ≤ (2 / L) * (∫ y in (0 : ℝ)..L, f y ^ 2) +
      2 * sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, f' y ^ 2) := by
  set If2 := ∫ y in (0 : ℝ)..L, f y ^ 2 with hIf2_def
  set If'2 := ∫ y in (0 : ℝ)..L, f' y ^ 2 with hIf'2_def
  have hIf2_nn : 0 ≤ If2 := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hfsq_deriv : ∀ s ∈ Icc 0 L,
      HasDerivAt (fun t => f t ^ 2) (2 * f s * f' s) s := by
    intro s hs
    have h := HasDerivAt.fun_pow (hf_deriv s hs) 2
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> (try rfl)
    ring
  have h2ff'_int : IntervalIntegrable (fun s => 2 * f s * f' s) volume 0 L :=
    (hff'_int.const_mul 2).congr (fun s _ => by ring)
  have habs_ff' : IntervalIntegrable (fun y => |f y * f' y|) volume 0 L := by
    have := hff'_int.norm
    simp only [Real.norm_eq_abs] at this
    exact this
  have hftc : ∀ y₀ ∈ Icc (0 : ℝ) L,
      ∫ s in y₀..x, (2 * f s * f' s) = f x ^ 2 - f y₀ ^ 2 := by
    intro y₀ hy₀
    have hsub : uIcc y₀ x ⊆ Icc 0 L := uIcc_subset_Icc hy₀ hx
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hfsq_deriv s (hsub hs))
      (h2ff'_int.mono (uIcc_subset_uIcc (Icc_subset_uIcc hy₀) (Icc_subset_uIcc hx))
        le_rfl)
  set Iff' := ∫ y in (0 : ℝ)..L, |f y * f' y|
  have hpointwise : ∀ y₀ ∈ Icc (0 : ℝ) L, f x ^ 2 ≤ f y₀ ^ 2 + 2 * Iff' := by
    intro y₀ hy₀
    have hftc_eq := hftc y₀ hy₀
    try simp only at hftc_eq
    have : f x ^ 2 = f y₀ ^ 2 + ∫ s in y₀..x, (2 * f s * f' s) := by
      linarith
    rw [this]
    suffices ∫ s in y₀..x, (2 * f s * f' s) ≤ 2 * Iff' by linarith
    calc ∫ s in y₀..x, (2 * f s * f' s)
        ≤ |∫ s in y₀..x, (2 * f s * f' s)| := le_abs_self _
      _ ≤ 2 * Iff' := by
        have habs_eq : (fun s => |2 * f s * f' s|) = fun s => 2 * |f s * f' s| := by
          funext s
          rw [show (2 : ℝ) * f s * f' s = 2 * (f s * f' s) from by ring,
            abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        have h_full_eq : ∫ s in (0 : ℝ)..L, |2 * f s * f' s| = 2 * Iff' := by
          simp_rw [habs_eq]
          exact intervalIntegral.integral_const_mul 2 _
        have h_abs_int : IntervalIntegrable (fun s => |2 * f s * f' s|) volume 0 L := by
          simp_rw [habs_eq]
          exact habs_ff'.const_mul 2
        rcases le_or_gt y₀ x with hle | hgt
        · calc |∫ s in y₀..x, (2 * f s * f' s)|
              ≤ ∫ s in y₀..x, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hy₀.1 hle hx.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc |∫ s in x..y₀, (2 * f s * f' s)|
              ≤ ∫ s in x..y₀, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hgt.le
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hx.1 hgt.le hy₀.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
  have havg : L * f x ^ 2 ≤ If2 + L * (2 * Iff') := by
    have hint_le : ∫ _ in (0 : ℝ)..L, f x ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (f y ^ 2 + 2 * Iff') :=
      intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hf_sq_int.add intervalIntegrable_const) (fun y hy => hpointwise y hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    rw [intervalIntegral.integral_add hf_sq_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    linarith
  have hcs : Iff' ≤ sqrt If2 * sqrt If'2 :=
    integral_abs_mul_le_sqrt hL hf_sq_int hf'_sq_int habs_ff'
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith [hcs]
end Chemotaxis.GagliardoNirenberg
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem StrictlyPositiveAtLeft.shift
    {u₀ : ℝ → ℝ} (h : StrictlyPositiveAtLeft u₀) (a : ℝ) :
    StrictlyPositiveAtLeft (fun x => u₀ (x + a)) := by
  rcases h with ⟨δ, hδ, hδle⟩
  refine ⟨δ, hδ, ?_⟩
  exact
    (tendsto_atBot_add_const_right atBot a tendsto_id).eventually hδle
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasStrictWaveUpperTailBound.hasWaveUpperTailBound
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasStrictWaveUpperTailBound p c U) :
    HasWaveUpperTailBound p c U := by
  intro x
  exact ⟨(h x).1, (h x).2.le⟩
theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x
theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩
theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩
theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩
/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)
/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff
/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1
/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2
/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith
/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)
theorem StableWaveParameterRegime.alpha_le
    {p : CMParams} (h : StableWaveParameterRegime p) :
    p.α ≤ p.m + p.γ - 1 := by
  rcases h with hneg | hpos
  · exact hneg.2
  · exact le_of_eq hpos.2.2
theorem StableWaveParameterRegime.MChi_eq_one_of_chi_neg
    {p : CMParams} (_h : StableWaveParameterRegime p) (hχ : p.χ < 0) :
    MChi p = 1 :=
  MChi_eq_one_of_chi_nonpos p (le_of_lt hχ)
theorem stabilitySpeedBaseline_eq_cStarStar (p : CMParams) :
    stabilitySpeedBaseline p = cStarStar p := by
  simp [stabilitySpeedBaseline, cStarStar, one_div]
theorem two_le_stabilitySpeedBaseline (p : CMParams) :
    2 ≤ stabilitySpeedBaseline p := by
  rw [stabilitySpeedBaseline_eq_cStarStar]
  exact cStarStar_ge_two p
theorem two_lt_of_stabilitySpeedBaseline_lt
    {p : CMParams} {threshold : ℝ → ℝ} {c : ℝ}
    (hlower : stabilitySpeedBaseline p ≤ threshold p.χ)
    (hc : threshold p.χ < c) :
    2 < c :=
  lt_of_le_of_lt (two_le_stabilitySpeedBaseline p) (lt_of_le_of_lt hlower hc)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
theorem stabilitySpeedBaseline_le_cStarStarWitness (p : CMParams) :
    stabilitySpeedBaseline p ≤ cStarStarWitness p p.χ := by
  have hpow_nonneg : 0 ≤ |p.χ| ^ (1 / 6 : ℝ) := Real.rpow_nonneg (abs_nonneg p.χ) _
  have hden_pos : 0 < 1 + |p.χ| ^ (1 / 6 : ℝ) := by linarith
  have hinv_le_one : (1 + |p.χ| ^ (1 / 6 : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  -- `γ + γ⁻¹ ≥ 2` from AM–GM (γ ≥ 1 > 0)
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le one_pos p.hγ
  have hγinv_pos : 0 < p.γ⁻¹ := inv_pos.mpr hγ_pos
  have hγ_mul : p.γ * p.γ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hγ_pos)
  have hge_two : (2 : ℝ) ≤ p.γ + p.γ⁻¹ := by
    nlinarith [sq_nonneg (p.γ - 1), hγ_mul, hγ_pos]
  unfold stabilitySpeedBaseline cStarStarWitness
  -- reduces to `1 + (1+t)⁻¹ ≤ γ + γ⁻¹` after cancelling `t = |χ|^{1/6}`
  nlinarith [hinv_le_one, hge_two]
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem weightRootMinus_pos
    {c A B : ℝ} (hB : 0 ≤ B)
    (hspeed : A + 2 * Real.sqrt (1 + B) < c) :
    0 < weightRootMinus c A B := by
  have hbase : 0 < 1 + B := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + B) := Real.sqrt_nonneg _
  have hcA : 0 < c - A := by linarith
  have hsqrt_lt :
      Real.sqrt (weightDiscriminant c A B) < c - A := by
    rw [Real.sqrt_lt' hcA]
    unfold weightDiscriminant
    nlinarith
  unfold weightRootMinus
  linarith
theorem weightQuadratic_neg_between_roots
    {c A B η : ℝ}
    (hdisc : 0 < weightDiscriminant c A B)
    (hminus : weightRootMinus c A B < η)
    (hplus : η < weightRootPlus c A B) :
    weightQuadratic c A B η < 0 := by
  rw [weightQuadratic_factor hdisc.le]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hminus) (sub_neg.mpr hplus)
theorem weightQuadratic_at_unperturbed_root
    {c A B k : ℝ} (hk : k ^ 2 - c * k + 1 = 0) :
    weightQuadratic c A B k = A * k + B := by
  unfold weightQuadratic
  nlinarith
theorem weightQuadratic_at_kappa
    {c A B : ℝ} (hc : 2 ≤ c) :
    weightQuadratic c A B (kappa c) = A * kappa c + B :=
  weightQuadratic_at_unperturbed_root (kappa_quadratic_eq_zero hc)
/-- The weak comparison, including the unperturbed case `A = B = 0`.
Unlike the strict comparison above, this needs no separate strict-correction
hypothesis. -/
theorem weight_kappa_le_rootMinus
    {c A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hspeed : A + 2 * Real.sqrt (1 + B) < c) :
    kappa c ≤ weightRootMinus c A B := by
  have hdisc : 0 < weightDiscriminant c A B :=
    weightDiscriminant_pos_of_speed hB hspeed
  have hbase : 1 ≤ 1 + B := by linarith
  have hsqrt_one : 1 ≤ Real.sqrt (1 + B) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (1 + B) := Real.sqrt_le_sqrt hbase
  have hcA : 2 < c - A := by linarith
  have hc : 2 < c := by linarith
  have hk_one : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hrootPlus_mid : (c - A) / 2 < weightRootPlus c A B := by
    have hsqrt_disc : 0 < Real.sqrt (weightDiscriminant c A B) :=
      Real.sqrt_pos.2 hdisc
    unfold weightRootPlus
    linarith
  have hk_plus : kappa c < weightRootPlus c A B := by
    have hmid : 1 < (c - A) / 2 := by linarith
    linarith
  have hk_nonneg : 0 ≤ kappa c := kappa_nonneg_of_two_le hc.le
  have hq_nonneg : 0 ≤ weightQuadratic c A B (kappa c) := by
    rw [weightQuadratic_at_kappa hc.le]
    positivity
  by_contra hnot
  have hminus : weightRootMinus c A B < kappa c := lt_of_not_ge hnot
  have hq_neg : weightQuadratic c A B (kappa c) < 0 :=
    weightQuadratic_neg_between_roots hdisc hminus hk_plus
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
namespace WaveStabilityBudget
theorem speed_at
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    h.A + 2 * Real.sqrt (1 + h.B) < c :=
  lt_of_le_of_lt h.speed_le hc
theorem discriminant_pos
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    0 < weightDiscriminant c h.A h.B :=
  weightDiscriminant_pos_of_speed h.B_nonneg (h.speed_at hc)
theorem rootMinus_pos
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    0 < weightRootMinus c h.A h.B :=
  weightRootMinus_pos h.B_nonneg (h.speed_at hc)
theorem kappa_le_rootMinus
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c : ℝ} (hc : cStarStar p.χ < c) :
    kappa c ≤ weightRootMinus c h.A h.B :=
  weight_kappa_le_rootMinus h.A_nonneg h.B_nonneg (h.speed_at hc)
theorem quadratic_neg
    {p : CMParams} {cStarStar : ℝ → ℝ}
    (h : WaveStabilityBudget p cStarStar)
    {c η : ℝ} (hc : cStarStar p.χ < c)
    (hminus : weightRootMinus c h.A h.B < η)
    (hcap : η < stabilityWeightCap p) :
    weightQuadratic c h.A h.B η < 0 :=
  weightQuadratic_neg_between_roots (h.discriminant_pos hc) hminus
    (hcap.trans (h.cap_between c hc).2)
end WaveStabilityBudget
end Chemotaxis.Paper1
end
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiZeroKPPFloor_hasDerivAt (C L lam t : ℝ) :
    HasDerivAt (chiZeroKPPFloor C L lam)
      (lam * (L - chiZeroKPPFloor C L lam t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hexp.const_mul (L - C)).const_sub L using 1 <;> (try rfl)
  simp [chiZeroKPPFloor]; ring
theorem chiZeroKPPFloor_le_target
    {C L lam t : ℝ} (hCL : C ≤ L) :
    chiZeroKPPFloor C L lam t ≤ L := by
  unfold chiZeroKPPFloor
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hCL) (Real.exp_nonneg _))
theorem chiZeroKPPFloor_ge_start
    {C L lam t : ℝ} (hCL : C ≤ L) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    C ≤ chiZeroKPPFloor C L lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiZeroKPPFloor
  have hgap : 0 ≤ L - C := sub_nonneg.mpr hCL
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiZeroKPPFloor_tendsto_target
    {C L lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstL : Tendsto (fun _t : ℝ => L) atTop (nhds L) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => L - C) atTop (nhds (L - C)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => L - (L - C) * Real.exp (-lam * t)) atTop (nhds L)
  simpa using hconstL.sub (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiNegKPPFloorRate_pos
    {alpha C L H : ℝ}
    (hCL : C < L)
    (hH : H < C * (1 - L ^ alpha)) :
    0 < chiNegKPPFloorRate alpha C L H := by
  have hden : 0 < L - C + 1 := by linarith
  unfold chiNegKPPFloorRate
  exact div_pos (sub_pos.mpr hH) hden
theorem chiNegKPPFloorRate_mul_gap_add_defect_le
    {alpha C L H : ℝ}
    (hCL : C < L)
    (hH : H < C * (1 - L ^ alpha)) :
    chiNegKPPFloorRate alpha C L H * (L - C) + H ≤
      C * (1 - L ^ alpha) := by
  let A : ℝ := C * (1 - L ^ alpha)
  have hgap : 0 < L - C := sub_pos.mpr hCL
  have hden : 0 < L - C + 1 := by linarith
  have hAH : 0 < A - H := sub_pos.mpr hH
  have hfrac : (L - C) / (L - C + 1) ≤ 1 := by
    exact (div_le_one hden).2 (by linarith)
  have hscaled : (A - H) * ((L - C) / (L - C + 1)) ≤ A - H := by
    simpa using mul_le_mul_of_nonneg_left hfrac hAH.le
  unfold chiNegKPPFloorRate
  dsimp [A] at hscaled
  calc
    ((C * (1 - L ^ alpha) - H) / (L - C + 1)) * (L - C) + H =
        (C * (1 - L ^ alpha) - H) *
            ((L - C) / (L - C + 1)) + H := by ring
    _ ≤ (C * (1 - L ^ alpha) - H) + H :=
      by linarith [hscaled]
    _ = C * (1 - L ^ alpha) := by ring
/-- The target-capped floor remains a reaction subsolution after adding the
fixed nonnegative defect `H` to its time derivative. -/
theorem chiNegKPPFloor_deriv_add_defect_le_reaction
    {alpha C L H t : ℝ}
    (halpha : 1 ≤ alpha) (hC : 0 < C) (hCL : C < L) (hL1 : L < 1)
    (hH : H < C * (1 - L ^ alpha)) (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L (chiNegKPPFloorRate alpha C L H)) t + H ≤
      reactionFun alpha
        (chiZeroKPPFloor C L (chiNegKPPFloorRate alpha C L H) t) := by
  let lam : ℝ := chiNegKPPFloorRate alpha C L H
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam :=
    chiNegKPPFloorRate_pos hCL hH
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hB0 : 0 ≤ B := hC.le.trans hBge
  have hL0 : 0 ≤ L := hB0.trans hBle
  have halpha0 : 0 ≤ alpha := zero_le_one.trans halpha
  have hpow : B ^ alpha ≤ L ^ alpha :=
    Real.rpow_le_rpow hB0 hBle halpha0
  have hLpow1 : L ^ alpha < 1 := by
    have halphaPos : 0 < alpha := lt_of_lt_of_le zero_lt_one halpha
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow hL0 hL1 halphaPos
  have hgapL : 0 ≤ 1 - L ^ alpha := by linarith
  have htimeBound : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget : lam * (L - C) + H ≤ C * (1 - L ^ alpha) := by
    simpa [lam] using
      chiNegKPPFloorRate_mul_gap_add_defect_le
        hCL hH
  have hreactionBound : C * (1 - L ^ alpha) ≤
      B * (1 - B ^ alpha) := by
    calc
      C * (1 - L ^ alpha) ≤ B * (1 - L ^ alpha) :=
        mul_le_mul_of_nonneg_right hBge hgapL
      _ ≤ B * (1 - B ^ alpha) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) hB0
  rw [hBderiv]
  unfold reactionFun
  have htimeDefect : lam * (L - B) + H ≤ lam * (L - C) + H := by
    linarith [htimeBound]
  exact htimeDefect.trans (hbudget.trans hreactionBound)
/-- Any fixed coefficient times the missing right-kernel mass can be made
smaller than a prescribed positive reaction budget by taking a sufficiently
wide buffer. -/
theorem exists_nonneg_buffer_exp_defect_lt
    {K budget : ℝ} (hbudget : 0 < budget) :
    ∃ R : ℝ, 0 ≤ R ∧ K * (Real.exp (-R) / 2) < budget := by
  have hneg : Tendsto (fun R : ℝ => -R) atTop atBot :=
    tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hscaled : Tendsto
      (fun R : ℝ => (K / 2) * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using hexp.const_mul (K / 2)
  have hsmall : ∀ᶠ R : ℝ in atTop,
      (K / 2) * Real.exp (-R) < budget :=
    hscaled (Iio_mem_nhds hbudget)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hsmall
  let R : ℝ := max R₀ 0
  refine ⟨R, le_max_right _ _, ?_⟩
  have hraw := hR₀ R (le_max_left _ _)
  calc
    K * (Real.exp (-R) / 2) = (K / 2) * Real.exp (-R) := by ring
    _ < budget := hraw
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
 lemma interval_constant_integral_compact
    {a b C : ℝ} (hab : a ≤ b) :
    ∫ _x : ℝ in Set.Icc a b, C = C * (b - a) := by
  simp [hab, mul_comm]
/-- Weighted convergence and the eventual spatial modulus imply uniform
late-time convergence on every prescribed closed co-moving interval. -/
theorem eventually_coMovingPath_close_on_Icc_of_weightedL2_of_spatialModulus
    {eta c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta)
    (hweighted : CoMovingWeightedL2Convergence eta c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c u) U)
    {a b : ℝ} :
    ∀ epsilon > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      ∀ z ∈ Set.Icc a b, |coMovingPath c u t z - U z| < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, Tmod, hmod_event⟩ :=
    hmod (epsilon / 2) (by positivity)
  let r : ℝ := delta / 2
  let C : ℝ := Real.exp (2 * eta * (a - r)) * (epsilon / 2) ^ 2
  let K : ℝ := C * (2 * r)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrdelta : r < delta := by
    dsimp [r]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hsmall : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy eta c u U t < K :=
    hweighted.2 (Iio_mem_nhds hK)
  obtain ⟨Tenergy, henergy⟩ :=
    eventually_atTop.1 (hweighted.1.and hsmall)
  refine ⟨max Tmod Tenergy, ?_⟩
  intro t ht z hz
  have htmod : Tmod ≤ t := (le_max_left _ _).trans ht
  have htenergy : Tenergy ≤ t := (le_max_right _ _).trans ht
  obtain ⟨hint, hsmall_t⟩ := henergy t htenergy
  by_contra hnot
  have hze : epsilon ≤ |coMovingPath c u t z - U z| :=
    le_of_not_gt hnot
  have hpointwise : ∀ y ∈ Set.Icc (z - r) (z + r),
      C ≤ Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2 := by
    intro y hy
    have hzy : |z - y| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hnear := hmod_event t z y htmod (hzy.trans_lt hrdelta)
    have hnear' :
        |(coMovingPath c u t z - U z) -
            (coMovingPath c u t y - U y)| < epsilon / 2 := by
      simpa [movingFrameError] using hnear
    have htriangle :
        |coMovingPath c u t z - U z| ≤
          |(coMovingPath c u t z - U z) -
              (coMovingPath c u t y - U y)| +
            |coMovingPath c u t y - U y| := by
      calc
        |coMovingPath c u t z - U z| =
            |((coMovingPath c u t z - U z) -
                (coMovingPath c u t y - U y)) +
              (coMovingPath c u t y - U y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hey : epsilon / 2 < |coMovingPath c u t y - U y| := by
      linarith
    have hybase : a - r ≤ y := by
      linarith [hz.1, hy.1]
    have hweight :
        Real.exp (2 * eta * (a - r)) ≤ Real.exp (2 * eta * y) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hybase (by positivity)
    have hsquare :
        (epsilon / 2) ^ 2 ≤ |coMovingPath c u t y - U y| ^ 2 := by
      nlinarith [abs_nonneg (coMovingPath c u t y - U y)]
    dsimp [C]
    exact mul_le_mul hweight hsquare (sq_nonneg _) (Real.exp_pos _).le
  have hconst_int :
      IntegrableOn (fun _y : ℝ => C) (Set.Icc (z - r) (z + r)) := by
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hrestricted_int : IntegrableOn
      (fun y : ℝ => Real.exp (2 * eta * y) *
        |coMovingPath c u t y - U y| ^ 2)
      (Set.Icc (z - r) (z + r)) := hint.integrableOn
  have hlower_restricted :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) ≤
        ∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2 :=
    MeasureTheory.setIntegral_mono_on hconst_int hrestricted_int
      measurableSet_Icc hpointwise
  have hrestricted_global :
      (∫ y : ℝ in Set.Icc (z - r) (z + r),
          Real.exp (2 * eta * y) *
            |coMovingPath c u t y - U y| ^ 2) ≤
        coMovingWeightedL2Energy eta c u U t := by
    exact MeasureTheory.setIntegral_le_integral hint
      (Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hinterval :
      (∫ _y : ℝ in Set.Icc (z - r) (z + r), C) = K := by
    rw [interval_constant_integral_compact]
    · dsimp [K]
      ring
    · linarith
  rw [hinterval] at hlower_restricted
  exact (not_lt_of_ge (hlower_restricted.trans hrestricted_global)) hsmall_t
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted first population derivative is the actual spatial
derivative. -/
theorem weightedPopulation_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : DifferentiableAt ℝ (u t) x) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (weightedPopulation η u U t)
      (weightedPopulationX η u U t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hu.hasDerivAt.sub hU.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (u t y - U y))
    (η * (Real.exp (η * x) * (u t x - U x)) +
      Real.exp (η * x) * (deriv (u t) x - deriv U x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise convergence together with a uniform square-integral bound
puts the limit in `L2`.  This is the endpoint-safe Fatou step used after the
generator cancellation; no dominating function is assumed. -/
theorem integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) volume)
    (hG_sq : ∀ n, Integrable (fun x : ℝ => (G n x) ^ 2) volume)
    (hbound : ∀ n, (∫ x : ℝ, (G n x) ^ 2) ≤ C)
    (hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x))) :
    Integrable (fun x : ℝ => (f x) ^ 2) volume ∧
      (∫ x : ℝ, (f x) ^ 2) ≤ C := by
  let H : ℕ → ℝ → ℝ := fun n x => (G n x) ^ 2
  let F : ℝ → ℝ := fun x => (f x) ^ 2
  have hHF : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (nhds (F x)) := by
    filter_upwards with x
    exact (continuous_pow 2).continuousAt.tendsto.comp (hconv x)
  have hHmeas : ∀ n, AEStronglyMeasurable (H n) volume := by
    intro n
    exact (hG_meas n).pow 2
  have hlintegral_le : ∀ n,
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ x : ℝ, 0 ≤ H n x := fun x => sq_nonneg _
    calc
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (H n x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hnonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, H n x) :=
        (ofReal_integral_eq_lintegral_ofReal (by
          simpa only [H] using hG_sq n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [H] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  have hFint : Integrable F volume :=
    MeasureTheory.integrable_of_tendsto hHF hHmeas hliminf_ne
  refine ⟨by simpa only [F] using hFint, ?_⟩
  have hfatou :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤
        liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop :=
    lintegral_enorm_le_liminf_of_tendsto hHF
      (fun n => (hHmeas n).aemeasurable.enorm)
  have hlintegralF_le :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤ ENNReal.ofReal C :=
    hfatou.trans hliminf_le
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x => sq_nonneg _
  have hlintegralF_eq :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
        ENNReal.ofReal (∫ x : ℝ, F x) := by
    calc
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (F x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hF_nonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, F x) :=
        (ofReal_integral_eq_lintegral_ofReal hFint
          (Eventually.of_forall hF_nonneg)).symm
  have hC : 0 ≤ C := by
    have hzero : 0 ≤ ∫ x : ℝ, (G 0 x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    exact hzero.trans (hbound 0)
  rw [hlintegralF_eq, ENNReal.ofReal_le_ofReal_iff hC] at hlintegralF_le
  simpa only [F] using hlintegralF_le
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
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem WholeLineCauchyCeilingRegime.of_nonpositive
    {p : CMParams} (hχ : p.χ ≤ 0) :
    WholeLineCauchyCeilingRegime p :=
  Or.inl hχ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
theorem CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {B : ℝ → ℝ}
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ t in atTop, coMovingWeightedL2Energy η c u U t ≤ B t)
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  unfold CoMovingWeightedL2Convergence
  refine ⟨henergy_int, ?_⟩
  have hnonneg : ∀ᶠ t in atTop, 0 ≤ coMovingWeightedL2Energy η c u U t :=
    Eventually.of_forall fun t => integral_nonneg fun z =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact squeeze_zero' hnonneg hbound hB
theorem CoMovingWeightedL2Convergence.of_eventual_exponential_decay
    {η c lam A : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hlam : 0 < lam)
    (hdecay : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy η c u U t ≤ A * Real.exp (-lam * t))
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence η c u U := by
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop := by
    simpa [mul_comm] using Filter.tendsto_id.atTop_mul_const hlam
  have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hupper : Tendsto (fun t : ℝ => A * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  exact CoMovingWeightedL2Convergence.of_eventual_bound_tendsto_zero
    hupper hdecay henergy_int
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem correctedCStarStar_baseline_le (p : CMParams) :
    stabilitySpeedBaseline p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (stabilitySpeedBaseline_le_cStarStarWitness p).trans
    (le_max_left _ _)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The corrected scalar energy coefficient is continuous in a positive
common profile bound.  Positivity is needed because some real powers have
negative exponents. -/
theorem weightCommonQuadratic_continuousAt
    (p : CMParams) {M : ℝ} (hM : 0 < M) (c η : ℝ) :
    ContinuousAt
      (fun R => weightQuadratic c
        (weightCommonA p R) (weightCommonB p R) η) M := by
  unfold weightQuadratic weightCommonA weightCommonB
    commonB1 commonB2 commonB3 commonB4
    commonResolverK fluxB1Cap
    fluxB2BoundFromDerivativeData
    weightCorrectedAFromBounds weightCorrectedBFromBounds
    correctedResolverCapFactor
  have hMne : M ≠ 0 := ne_of_gt hM
  have hpow_mg : ContinuousAt (fun R : ℝ => R ^ (p.m + p.γ - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m1 : ContinuousAt (fun R : ℝ => R ^ (p.m - 1)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_2g1 : ContinuousAt (fun R : ℝ => R ^ (2 * (p.γ - 1))) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_g : ContinuousAt (fun R : ℝ => R ^ p.γ) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m2 : ContinuousAt (fun R : ℝ => R ^ (p.m - 2)) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  have hpow_m : ContinuousAt (fun R : ℝ => R ^ p.m) M :=
    continuousAt_id.rpow_const (Or.inl hMne)
  fun_prop
/-- Strict negativity of the corrected scalar coefficient persists at some
strictly larger positive common bound. -/
theorem exists_common_bound_gt_of_quadratic_neg
    (p : CMParams) {M0 c η : ℝ} (hM0 : 0 < M0)
    (hneg : weightQuadratic c
      (weightCommonA p M0) (weightCommonB p M0) η < 0) :
    ∃ M : ℝ, M0 < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  let f : ℝ → ℝ := fun M => weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) η
  have hcont : ContinuousAt f M0 := by
    exact weightCommonQuadratic_continuousAt p hM0 c η
  have hbase : f M0 < 0 := by
    simpa [f] using hneg
  have hpre : f ⁻¹' Set.Iio 0 ∈ 𝓝 M0 :=
    hcont (Iio_mem_nhds hbase)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  refine ⟨M0 + δ / 2, by linarith, ?_⟩
  have hmem : M0 + δ / 2 ∈ Metric.ball M0 δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact hball hmem
/-- Specialization of the continuity choice at the paper's asymptotic
ceiling `MChi`. -/
theorem exists_common_bound_gt_MChi_of_quadratic_neg
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ}
    (hneg : weightQuadratic c
      (weightConcreteA p) (weightConcreteB p) η < 0) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_of_quadratic_neg p hregime.MChi_pos
  have hsimpa := hneg
  simp only [gt_iff_lt] at hsimpa ⊢; exact hsimpa
/-- Every admissible corrected root-window weight admits a strictly larger
common bound while retaining the negative energy coefficient. -/
theorem exists_common_bound_gt_MChi_of_weight_window
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    {c η : ℝ} (hc : correctedCStarStar p p.χ < c)
    (hminus : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < η)
    (hcap : η < stabilityWeightCap p) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c
        (weightCommonA p M) (weightCommonB p M) η < 0 := by
  apply exists_common_bound_gt_MChi_of_quadratic_neg p hregime
  simpa using (weightConcreteStabilityBudget p hregime).quadratic_neg
    hc hminus hcap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedEnergy_eq_coMovingWeightedL2Energy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedEnergy η c u U t =
      coMovingWeightedL2Energy η c u U t := by
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy coMovingWeightedL2Energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold weightedPopulation coMovingPath
  rw [sq_abs, mul_pow]
  have hexp : Real.exp (η * x) ^ 2 = Real.exp (2 * η * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring
/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- A continuously differentiable real function whose value and derivative
are square-integrable is uniformly bounded.  The displayed constant is the
unit-interval Agmon bound with both local integrals enlarged to the whole
line. -/
theorem wholeLine_H1_sq_pointwise_le
    {f f' : ℝ → ℝ}
    (hf : Continuous f)
    (hf' : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : Integrable (fun x => f x ^ 2))
    (hf'2 : Integrable (fun x => f' x ^ 2))
    (x : ℝ) :
    f x ^ 2 ≤
      2 * (∫ y, f y ^ 2) +
        2 * Real.sqrt (∫ y, f y ^ 2) *
          Real.sqrt (∫ y, f' y ^ 2) := by
  let g : ℝ → ℝ := fun y => f (x + y)
  let g' : ℝ → ℝ := fun y => f' (x + y)
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hg' : Continuous g' := hf'.comp (continuous_const.add continuous_id)
  have hgderiv : ∀ y, HasDerivAt g (g' y) y := by
    intro y
    have hsimpa := (hderiv (x + y)).comp y
        ((hasDerivAt_const y x).add (hasDerivAt_id y))
    simp only [zero_add, mul_one, g, g'] at hsimpa ⊢; exact hsimpa
  have hg2 : Integrable (fun y => g y ^ 2) := by
    simpa [g, add_comm] using hf2.comp_add_right x
  have hg'2 : Integrable (fun y => g' y ^ 2) := by
    simpa [g', add_comm] using hf'2.comp_add_right x
  have hgg' : Integrable (fun y => g y * g' y) :=
    integrable_mul_of_sq_integrable_of_continuous hg hg' hg2 hg'2
  have hlocal := Chemotaxis.GagliardoNirenberg.agmon_inequality_interval
    (L := (1 : ℝ)) (by norm_num) hg.continuousOn
    (fun y _hy => hgderiv y) (hg'.intervalIntegrable 0 1)
    hg2.intervalIntegrable hg'2.intervalIntegrable
    hgg'.intervalIntegrable (x := (0 : ℝ)) (by norm_num)
  have hI :
      (∫ y in (0 : ℝ)..1, g y ^ 2) ≤ ∫ y, g y ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun y => sq_nonneg (g y)) hg2
  have hI' :
      (∫ y in (0 : ℝ)..1, g' y ^ 2) ≤ ∫ y, g' y ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun y => sq_nonneg (g' y)) hg'2
  have hI0 : 0 ≤ ∫ y in (0 : ℝ)..1, g y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg (g y))
  have hI'0 : 0 ≤ ∫ y in (0 : ℝ)..1, g' y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg (g' y))
  have hsqrt := Real.sqrt_le_sqrt hI'
  have hprod :
      2 * Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) *
          Real.sqrt (∫ y in (0 : ℝ)..1, g' y ^ 2) ≤
        2 * Real.sqrt (∫ y, g y ^ 2) * Real.sqrt (∫ y, g' y ^ 2) := by
    have hsqrt0 : 0 ≤ Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) :=
      Real.sqrt_nonneg _
    have hsqrtI := Real.sqrt_le_sqrt hI
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsqrtI (by norm_num)) hsqrt
      (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hbound := hlocal.trans (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num)) hprod)
  have hgint : (∫ y, g y ^ 2) = ∫ y, f y ^ 2 := by
    simpa [g] using
      (integral_add_left_eq_self (fun y : ℝ => f y ^ 2) x)
  have hg'int : (∫ y, g' y ^ 2) = ∫ y, f' y ^ 2 := by
    simpa [g'] using
      (integral_add_left_eq_self (fun y : ℝ => f' y ^ 2) x)
  simpa [g, hgint, hg'int] using hbound
/-- Existential uniform bound form of the whole-line `H¹` estimate. -/
theorem exists_uniform_abs_bound_of_wholeLine_H1
    {f f' : ℝ → ℝ}
    (hf : Continuous f)
    (hf' : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : Integrable (fun x => f x ^ 2))
    (hf'2 : Integrable (fun x => f' x ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  let K : ℝ :=
    2 * (∫ y, f y ^ 2) +
      2 * Real.sqrt (∫ y, f y ^ 2) *
        Real.sqrt (∫ y, f' y ^ 2)
  have hK0 : 0 ≤ K := by
    exact (sq_nonneg (f 0)).trans
      (wholeLine_H1_sq_pointwise_le hf hf' hderiv hf2 hf'2 0)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro x
  have hx := wholeLine_H1_sq_pointwise_le hf hf' hderiv hf2 hf'2 x
  change f x ^ 2 ≤ K at hx
  have hsqrt : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK0
  nlinarith [sq_abs (f x), abs_nonneg (f x), Real.sqrt_nonneg K]
/-- The formal weighted derivative is continuous under spatial `C²`
regularity of the solution slice and wave profile. -/
theorem weightedPopulationX_continuous
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    Continuous (weightedPopulationX eta u U t) := by
  have hW : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    fun_prop
  unfold weightedPopulationX
  exact (continuous_const.mul hW).add
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hu2.continuous_deriv (by norm_num)).sub
        (hU2.continuous_deriv (by norm_num))))
/-- Weighted `H¹` regularity at one positive slice gives the uniform
pointwise weighted-error envelope used in (5.38). -/
theorem exists_weightedPopulation_uniform_abs_bound_of_H1
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta u U t x ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta u U t x ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      |weightedPopulation eta u U t x| ≤ C := by
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    fun_prop
  have hWxcont : Continuous (weightedPopulationX eta u U t) :=
    weightedPopulationX_continuous hu2 hU2
  have hderiv : ∀ x, HasDerivAt
      (weightedPopulation eta u U t)
      (weightedPopulationX eta u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      (hu2.differentiable (by norm_num) x)
      (hU2.differentiable (by norm_num) x)
  exact exists_uniform_abs_bound_of_wholeLine_H1
    hWcont hWxcont hderiv hW2 hWx2
/-- Unconjugating the weighted `H¹` bound gives the precise exponentially
decaying pointwise perturbation envelope from the paper's (5.38). -/
theorem exists_weightedDifference_pointwise_envelope_of_H1
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta u U t x ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta u U t x ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      |u t x - U x| ≤ C * Real.exp (-eta * x) := by
  rcases exists_weightedPopulation_uniform_abs_bound_of_H1
      hu2 hU2 hW2 hWx2 with ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro x
  have hraw := hbound x
  rw [weightedPopulation, abs_mul,
    abs_of_pos (Real.exp_pos _)] at hraw
  have hexp : Real.exp (-eta * x) * Real.exp (eta * x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    |u t x - U x| =
        Real.exp (-eta * x) *
          (Real.exp (eta * x) * |u t x - U x|) := by
            rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (-eta * x) * C :=
      mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = C * Real.exp (-eta * x) := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventually dissipative scalar energy decays exponentially from some
strictly positive tail time.  The continuity and derivative hypotheses are
needed only on the open positive-time half-line. -/
theorem scalarEnergy_eventual_exponential_bound_of_eventual_positive_time_deriv
    {E : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn E (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt E (deriv E t) t)
    (hgrowth : ∀ᶠ t in atTop, deriv E t ≤ C * E t) :
    ∃ a : ℝ, 0 < a ∧
      ∀ t : ℝ, a ≤ t → E t ≤ E a * Real.exp (C * (t - a)) := by
  rcases eventually_atTop.1 hgrowth with ⟨T, hT⟩
  let a : ℝ := max 1 T
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left 1 T)
  have hTa : T ≤ a := le_max_right 1 T
  refine ⟨a, ha_pos, ?_⟩
  intro t hat
  have hcont_at : ContinuousOn E (Set.Icc a t) := by
    apply hcont.mono
    intro s hs
    exact lt_of_lt_of_le ha_pos hs.1
  have hderiv_at : ∀ s ∈ Set.Ico a t,
      HasDerivWithinAt E (deriv E s) (Set.Ici s) s := by
    intro s hs
    exact (hderiv s (lt_of_lt_of_le ha_pos hs.1)).hasDerivWithinAt
  have hgrowth_at : ∀ s ∈ Set.Ico a t,
      deriv E s ≤ C * E s + 0 := by
    intro s hs
    simpa using hT s (hTa.trans hs.1)
  have hgronwall := le_gronwallBound_of_liminf_deriv_right_le
    (f := E) (f' := fun s => deriv E s)
    (δ := E a) (K := C) (ε := 0) (a := a) (b := t)
    hcont_at
    (fun s hs r hr => (hderiv_at s hs).liminf_right_slope_le hr)
    (le_refl _) hgrowth_at t ⟨hat, le_rfl⟩
  simpa only [gronwallBound_ε0] using hgronwall
/-- The canonical weighted energy converges to zero when its positive-time
derivative is eventually bounded by a strictly negative multiple of itself.
Eventual integrability is retained explicitly to exclude the convention that
the integral of a non-integrable function is zero. -/
theorem CoMovingWeightedL2Convergence.of_weightedEnergy_eventual_decay
    {eta c C : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hC : C < 0)
    (hcont : ContinuousOn
      (weightedEnergy eta c u U) (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (weightedEnergy eta c u U)
        (deriv (weightedEnergy eta c u U) t) t)
    (hgrowth : ∀ᶠ t in atTop,
      deriv (weightedEnergy eta c u U) t ≤
        C * weightedEnergy eta c u U t)
    (henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * eta * z) * |u t (z + c * t) - U z| ^ 2)) :
    CoMovingWeightedL2Convergence eta c u U := by
  rcases
      scalarEnergy_eventual_exponential_bound_of_eventual_positive_time_deriv
        hcont hderiv hgrowth with
    ⟨a, _ha, hdecay_tail⟩
  let lam : ℝ := -C
  let A : ℝ := weightedEnergy eta c u U a * Real.exp (-C * a)
  have hlam : 0 < lam := by
    dsimp [lam]
    linarith
  have hdecay : ∀ᶠ t in atTop,
      coMovingWeightedL2Energy eta c u U t ≤
        A * Real.exp (-lam * t) := by
    filter_upwards [eventually_ge_atTop a] with t hat
    rw [← weightedEnergy_eq_coMovingWeightedL2Energy]
    calc
      weightedEnergy eta c u U t ≤
          weightedEnergy eta c u U a * Real.exp (C * (t - a)) :=
        hdecay_tail t hat
      _ = A * Real.exp (-lam * t) := by
        dsimp [A, lam]
        have hsign : - -C * t = C * t := by ring
        rw [hsign, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  exact CoMovingWeightedL2Convergence.of_eventual_exponential_decay
    hlam hdecay henergy_int
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The explicit target-capped floor is a finite-slab lower barrier for the
nonpositive-sensitivity equation whenever the exponentially small resolver
tail defect fits inside its reserved reaction budget. -/
theorem leftHalfLine_ge_chiNegKPPFloor_of_buffer
    (p : CMParams) (hchi : p.χ ≤ 0)
    {T x₀ R c M C L : ℝ} {q : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) (hLM : L ≤ M)
    (hdefectSmall :
      (-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ) <
        C * (1 - L ^ p.α))
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, C ≤ q 0 x)
    (hbuffer : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x ∈ Set.Icc x₀ (x₀ + R), L ≤ q t x)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      chiZeroKPPFloor C L
        (chiNegKPPFloorRate p.α C L
          ((-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ))) t ≤
        q t x := by
  let H : ℝ :=
    (-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ)
  let lam : ℝ := chiNegKPPFloorRate p.α C L H
  have hH : 0 ≤ H := by
    dsimp [H]
    exact mul_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hM _))
  have hlam : 0 < lam := by
    exact chiNegKPPFloorRate_pos hCL (by simpa [H] using hdefectSmall)
  have hHsmall : H < C * (1 - L ^ p.α) := by
    simpa only [H] using hdefectSmall
  apply leftHalfLine_ge_of_buffered_nonpositive_resolver_reaction_subsolution
      p hchi hT hR hM hH (by exact le_rfl) hcontq
      (b := chiZeroKPPFloor C L lam)
  · unfold chiZeroKPPFloor
    fun_prop
  · exact hqrange
  · intro t ht
    constructor
    · exact hC.le.trans (chiZeroKPPFloor_ge_start hCL.le hlam.le ht.1)
    · exact (chiZeroKPPFloor_le_target hCL.le).trans hLM
  · simpa [lam, H] using hinit
  · intro t ht x hx
    exact (chiZeroKPPFloor_le_target hCL.le).trans (hbuffer t ht x hx)
  · exact htimeq
  · exact hspace1q
  · exact hspace2q
  · intro t ht
    exact (chiZeroKPPFloor_hasDerivAt C L lam t).differentiableAt.hasDerivAt
  · exact hpdeq
  · intro t ht
    simpa only [lam] using
      chiNegKPPFloor_deriv_add_defect_le_reaction
        p.hα hC hCL hL1 hHsmall ht.1.le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- After the first restart step, the preferred canonical segment is always
evaluated at least one full step away from its initial face. -/
theorem wholeLineCauchyGlobalStep_le_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ}
    (ht : wholeLineCauchyGlobalStep p u₀ ≤ t) :
    wholeLineCauchyGlobalStep p u₀ ≤
      wholeLineCauchyGlobalLocalTime p u₀ t := by
  let δ := wholeLineCauchyGlobalStep p u₀
  have hδ : 0 < δ := wholeLineCauchyGlobalStep_pos p u₀
  have ht0 : 0 ≤ t := hδ.le.trans ht
  have hratio1 : 1 ≤ t / δ := by
    exact (le_div_iff₀ hδ).2 (by simpa [δ] using ht)
  have hratio0 : 0 ≤ t / δ := zero_le_one.trans hratio1
  generalize hk : Nat.floor (t / δ) = k
  cases k with
  | zero =>
      have hlt : t / δ < 1 := by
        simpa [hk] using Nat.lt_floor_add_one (t / δ)
      exact (not_lt_of_ge hratio1 hlt).elim
  | succ n =>
      have hklo : (((n + 1 : ℕ) : ℝ)) ≤ t / δ := by
        have := Nat.floor_le hratio0
        rw [hk] at this
        simpa [Nat.succ_eq_add_one] using this
      have hklo' : (((n + 1 : ℕ) : ℝ)) * δ ≤ t :=
        (le_div_iff₀ hδ).mp hklo
      have hk' :
          Nat.floor (t / wholeLineCauchyGlobalStep p u₀) = n + 1 := by
        simpa [δ] using hk
      unfold wholeLineCauchyGlobalLocalTime wholeLineCauchyGlobalIndex
      rw [if_pos ht0, hk']
      simp only [Nat.pred_succ]
      dsimp [δ] at hklo'
      push_cast at hklo'
      linarith
theorem wholeLineCauchySliceHolderWindowConst_nonneg
    (p : CMParams) {M C a b theta : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b)
    (htheta1 : theta < 1) :
    0 ≤ wholeLineCauchySliceHolderWindowConst p M C a b theta := by
  unfold wholeLineCauchySliceHolderWindowConst
  dsimp only
  have hden : 0 < (1 - theta) / 2 := by linarith
  positivity
/-- The explicit slice coefficient is bounded uniformly when the datum norm
and the positive time window have common bounds. -/
theorem wholeLineCauchySliceHolderConst_le_window
    (p : CMParams) {M C a b t theta : ℝ} {u₀ : WholeLineBUC}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hnorm : ‖u₀‖ ≤ C)
    (ha : 0 < a) (ht : t ∈ Set.Icc a b)
    (htheta1 : theta < 1) :
    wholeLineCauchySliceHolderConst p M u₀ t theta ≤
      wholeLineCauchySliceHolderWindowConst p M C a b theta := by
  have ht0 : 0 ≤ t := ha.le.trans ht.1
  have hb0 : 0 ≤ b := ht0.trans ht.2
  have hneg : (-(1 / 2 : ℝ)) ≤ 0 := by norm_num
  have hpowNeg : t ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha ht.1 hneg
  have hexp : 0 < (1 - theta) / 2 := by linarith
  have hpowPos : t ^ ((1 - theta) / 2 : ℝ) ≤
      b ^ ((1 - theta) / 2 : ℝ) :=
    Real.rpow_le_rpow ht0 ht.2 hexp.le
  have hsqrt : Real.sqrt t ≤ Real.sqrt b := Real.sqrt_le_sqrt ht.2
  let A : ℝ := 2 / Real.sqrt (4 * Real.pi)
  let MF : ℝ := M ^ p.m * M ^ p.γ
  let MR : ℝ := M + M * (1 + M ^ p.α)
  let G : ℝ :=
    (2 : ℝ) ^ (1 - theta) *
      ((5 * Real.sqrt 2 / 2) ^ theta *
        (2 / Real.sqrt (4 * Real.pi)) ^ (1 - theta)) * MF
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMF : 0 ≤ MF := by dsimp [MF]; positivity
  have hMR : 0 ≤ MR := by dsimp [MR]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hheat1 : A * ‖u₀‖ * t ^ (-(1 / 2 : ℝ)) ≤
      A * C * a ^ (-(1 / 2 : ℝ)) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm hA) hpowNeg
      (Real.rpow_nonneg ht0 _) (mul_nonneg hA hC)
  have hheat2 : 2 * ‖u₀‖ ≤ 2 * C := by nlinarith
  have hgrad : G * (t ^ ((1 - theta) / 2 : ℝ) /
        ((1 - theta) / 2)) ≤
      G * (b ^ ((1 - theta) / 2 : ℝ) / ((1 - theta) / 2)) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpowPos hexp.le) hG
  have hvalue1 : A * MR * (2 * Real.sqrt t) ≤
      A * MR * (2 * Real.sqrt b) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hA hMR)
  have hvalue2 : 2 * (MR * t) ≤ 2 * (MR * b) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht.2 hMR) (by norm_num)
  unfold wholeLineCauchySliceHolderConst
    wholeLineCauchySliceHolderWindowConst
  dsimp only
  exact add_le_add
    (add_le_add (max_le_max hheat1 hheat2)
      (mul_le_mul_of_nonneg_left
        (by simpa [G, MF, mul_assoc] using hgrad) (abs_nonneg p.χ)))
    (max_le_max hvalue1 hvalue2)
/-- Every global canonical slice after the first restart step has one common
spatial `C^(1/2)` coefficient. -/
theorem wholeLineCauchyGlobal_slice_holder_eventual
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t x y : ℝ,
      wholeLineCauchyGlobalStep p u₀ ≤ t →
      |wholeLineCauchyGlobalU p u₀ t x -
          wholeLineCauchyGlobalU p u₀ t y| ≤
        H * |x - y| ^ (1 / 2 : ℝ) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let C := wholeLineCauchyStableCeiling p u₀
  let a := wholeLineCauchyGlobalStep p u₀
  let b := wholeLineCauchyGlobalSegmentTime p u₀
  let theta : ℝ := 1 / 2
  let H := wholeLineCauchySliceHolderWindowConst p M C a b theta
  have hM : 0 ≤ M := (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hC : 0 ≤ C :=
    zero_le_one.trans (wholeLineCauchyStableCeiling_one_le hregime u₀)
  have ha : 0 < a := wholeLineCauchyGlobalStep_pos p u₀
  have hb : 0 ≤ b := (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have htheta0 : 0 < theta := by norm_num [theta]
  have htheta1 : theta < 1 := by norm_num [theta]
  have hH : 0 ≤ H :=
    wholeLineCauchySliceHolderWindowConst_nonneg p hM hC ha hb htheta1
  refine ⟨H, hH, ?_⟩
  intro t x y ht
  have ht0 : 0 ≤ t := ha.le.trans ht
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  have hqa : a ≤ q := by
    simpa [a, q] using wholeLineCauchyGlobalStep_le_localTime p u₀ ht
  have hqb : q ≤ b := by
    exact (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht0).le
  have hq0 : 0 < q := ha.trans_le hqa
  let z : Set.Icc (0 : ℝ) b := ⟨q, hq0.le, hqb⟩
  let w : WholeLineBUC := wholeLineCauchyGlobalDatum p u₀ n
  have hw := (wholeLineCauchyGlobalDatum_segment_bounds
    p hregime u₀ hu₀ n).1
  have hnorm : ‖w‖ ≤ C := by
    change ‖w.1‖ ≤ C
    apply (BoundedContinuousFunction.norm_le hC).2
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 r)]
    exact hw.2 r
  have hraw := wholeLineCauchyBUCMildFixedPoint_slice_Ctheta_explicit
    p hM hb w (wholeLineCauchyGlobalSegmentTime_rate p u₀) z hq0
      htheta0 htheta1
  have hcoeff :
      wholeLineCauchySliceHolderConst p M w q theta ≤ H := by
    exact wholeLineCauchySliceHolderConst_le_window p hM hC hnorm ha
      ⟨hqa, hqb⟩ htheta1
  have hsegment :
      |(wholeLineCauchyGlobalSegment p u₀ n z).1 x -
          (wholeLineCauchyGlobalSegment p u₀ n z).1 y| ≤
        H * |x - y| ^ theta := by
    calc
      |(wholeLineCauchyGlobalSegment p u₀ n z).1 x -
          (wholeLineCauchyGlobalSegment p u₀ n z).1 y| ≤
          wholeLineCauchySliceHolderConst p M w q theta *
            |x - y| ^ theta := by
              simpa [wholeLineCauchyGlobalSegment, M, b, w, n, q, z]
                using hraw.2 x y
      _ ≤ H * |x - y| ^ theta :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg (abs_nonneg _) _)
  have heq := wholeLineCauchyGlobalBUC_eq_segment p u₀ ht0
  have heq' : wholeLineCauchyGlobalBUC p u₀ t =
      wholeLineCauchyGlobalSegment p u₀ n z := by
    simpa [n, q, z, b] using heq
  change |(wholeLineCauchyGlobalBUC p u₀ t).1 x -
      (wholeLineCauchyGlobalBUC p u₀ t).1 y| ≤ _
  rw [heq']
  simpa [theta] using hsegment
/-- The canonical global solution supplies the spatial equicontinuity half of
Step 4.  Translation to the wave frame does not change spatial distances. -/
theorem wholeLineCauchyGlobal_eventuallyUniformMovingFrameSpatialModulus
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) :
    EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U := by
  rcases wholeLineCauchyGlobal_slice_holder_eventual p hregime u₀ hu₀ with
    ⟨H, hH, hholder⟩
  have hU := travelingWave_U_uniformContinuous hTW hreg.U_cont
  rw [Metric.uniformContinuous_iff] at hU
  intro ε hε
  obtain ⟨δU, hδU, hUmod⟩ := hU (ε / 2) (by positivity)
  let ρ : ℝ := ε / (2 * (H + 1))
  let δH : ℝ := ρ ^ 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hδH : 0 < δH := sq_pos_of_pos hρ
  have hHρ : H * ρ < ε / 2 := by
    have hfrac : H / (H + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    calc
      H * ρ = (ε / 2) * (H / (H + 1)) := by
        dsimp [ρ]
        field_simp [show H + 1 ≠ 0 by linarith]
      _ < (ε / 2) * 1 :=
        mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = ε / 2 := by ring
  refine ⟨min δU δH, lt_min hδU hδH,
    wholeLineCauchyGlobalStep p u₀, ?_⟩
  intro t x y ht hxy
  have hxyU : dist x y < δU := by
    rw [Real.dist_eq]
    exact hxy.trans_le (min_le_left _ _)
  have hUxy : |U x - U y| < ε / 2 := by
    simpa [Real.dist_eq] using hUmod hxyU
  have hxyH : |x - y| < δH :=
    hxy.trans_le (min_le_right _ _)
  have hsqrt : Real.sqrt |x - y| < ρ := by
    have hsqrt' := Real.sqrt_lt_sqrt (abs_nonneg (x - y)) hxyH
    simpa [δH, Real.sqrt_sq hρ.le] using hsqrt'
  have hpow : H * |x - y| ^ (1 / 2 : ℝ) < ε / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left hsqrt.le hH).trans_lt hHρ
  have huxy := hholder t (x + c * t) (y + c * t) ht
  have hshift : |(x + c * t) - (y + c * t)| = |x - y| := by
    congr 1
    ring
  rw [hshift] at huxy
  have huxy' :
      |wholeLineCauchyGlobalU p u₀ t (x + c * t) -
          wholeLineCauchyGlobalU p u₀ t (y + c * t)| < ε / 2 :=
    huxy.trans_lt hpow
  simp only [movingFrameError, coMovingPath, zero_mul, sub_zero]
  calc
    |(wholeLineCauchyGlobalU p u₀ t (x + c * t) - U x) -
        (wholeLineCauchyGlobalU p u₀ t (y + c * t) - U y)| ≤
        |wholeLineCauchyGlobalU p u₀ t (x + c * t) -
          wholeLineCauchyGlobalU p u₀ t (y + c * t)| +
          |U x - U y| := by
            calc
              _ = |(wholeLineCauchyGlobalU p u₀ t (x + c * t) -
                    wholeLineCauchyGlobalU p u₀ t (y + c * t)) -
                  (U x - U y)| := by ring_nf
              _ ≤ _ := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add huxy' hUxy
    _ = ε := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- An arbitrary admissible constant ceiling is preserved by every recursive
datum and every canonical segment.  The larger construction clamp is supplied
independently by `wholeLineCauchyGlobalDatum_segment_bounds`. -/
theorem wholeLineCauchyGlobalDatum_segment_le_ceiling
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC1 : 1 ≤ C)
    (hmargin : 1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤ C) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤ C) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤ C := by
        simpa [wholeLineCauchyGlobalDatum] using hinit
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Icc
        p hregime (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hC1 hmargin hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤ C := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_stable_ceiling_Icc
        p hregime (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hC1 hmargin hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- The glued canonical solution inherits any admissible constant ceiling. -/
theorem wholeLineCauchyGlobal_le_ceiling
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC1 : 1 ≤ C)
    (hmargin : 1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α)
    (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ C := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_ceiling
      p hregime u₀ hu₀ C hC1 hmargin hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤ C
  rw [heq']
  exact hbound
/-- Proposition 1.1, equation (1.8), for the canonical solution in the
nonpositive-sensitivity branch. -/
theorem wholeLineCauchyGlobal_le_max_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (M : ℝ) (hinit : ∀ x, u₀.1 x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ max 1 M := by
  let C : ℝ := max 1 M
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hmargin :
      1 + max p.χ 0 * C ^ (p.m + p.γ - 1) ≤ C ^ p.α := by
    have hpow : 1 ≤ C ^ p.α :=
      Real.one_le_rpow hC1 (zero_le_one.trans p.hα)
    simpa [max_eq_right hχ] using hpow
  apply wholeLineCauchyGlobal_le_ceiling p
    (WholeLineCauchyCeilingRegime.of_nonpositive hχ)
    u₀ hu₀ C hC1 hmargin
  · intro y
    exact (hinit y).trans (le_max_right _ _)
  · exact ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyExpCeiling_zero (C : ℝ) :
    wholeLineCauchyExpCeiling C 0 = C := by
  simp [wholeLineCauchyExpCeiling]
theorem wholeLineCauchyExpCeiling_one_le
    {C t : ℝ} (hC : 1 ≤ C) :
    1 ≤ wholeLineCauchyExpCeiling C t := by
  unfold wholeLineCauchyExpCeiling
  have hmul : 0 ≤ (C - 1) * Real.exp (-t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpCeiling_restart (C a s : ℝ) :
    wholeLineCauchyExpCeiling (wholeLineCauchyExpCeiling C a) s =
      wholeLineCauchyExpCeiling C (a + s) := by
  unfold wholeLineCauchyExpCeiling
  rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
  field_simp
  ring
/-- Time continuity passes the moving ceiling to the closed construction
endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyExpCeiling C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
    p hχ hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyExpCeiling C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyExpCeiling C) := by
      unfold wholeLineCauchyExpCeiling
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepExpCeiling_one_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : 1 ≤ C) (n : ℕ) :
    1 ≤ wholeLineCauchyStepExpCeiling p u₀ C n :=
  wholeLineCauchyExpCeiling_one_le hC
theorem wholeLineCauchyStepExpCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyExpCeiling
        (wholeLineCauchyStepExpCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepExpCeiling, wholeLineCauchyExpCeiling_restart]
  unfold wholeLineCauchyStepExpCeiling
  congr 1
  norm_num [Nat.cast_add, Nat.cast_one]
  ring
/-- The exponential ceiling is propagated through every recursive restart
datum and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_le_expCeiling
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepExpCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyExpCeiling
          (wholeLineCauchyStepExpCeiling p u₀ C n) z.1) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hχ
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepExpCeiling,
          wholeLineCauchyExpCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC 0) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepExpCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the carrying
capacity ceiling `1`. -/
theorem wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyExpCeiling C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_expCeiling
      p hχ u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyExpCeiling_restart C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyExpCeiling C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyExpCeiling
            (wholeLineCauchyStepExpCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyExpCeiling C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepExpCeiling, δ] using hrestart
    _ = wholeLineCauchyExpCeiling C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
theorem wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀) 1 := by
  let C : ℝ := max 1 ‖u₀‖
  have hC : 1 ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hdecay : Tendsto (fun t : ℝ =>
      (C - 1) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop, (C - 1) * Real.exp (-t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound := wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    p hχ u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyExpCeiling] at hbound
  linarith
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
theorem capWeight_le_full (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * z) := by
  unfold capWeight
  apply div_le_self (Real.exp_pos _).le
  nlinarith [Real.exp_pos (2 * eta * (z - R))]
theorem capWeight_mono_R {eta : ℝ} (heta : 0 ≤ eta) (z : ℝ) :
    Monotone (fun R => capWeight eta R z) := by
  intro R₁ R₂ hR
  unfold capWeight
  have hexp : Real.exp (2 * eta * (z - R₂)) ≤
      Real.exp (2 * eta * (z - R₁)) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
theorem capWeight_tendsto_full {eta : ℝ} (heta : 0 < eta) (z : ℝ) :
    Tendsto (fun R => capWeight eta R z) atTop
      (nhds (Real.exp (2 * eta * z))) := by
  have hlinear : Tendsto (fun R : ℝ => 2 * eta * (z - R)) atTop atBot := by
    have hneg : -2 * eta < 0 := by linarith
    have hbase : Tendsto (fun R : ℝ => (-2 * eta) * R + 2 * eta * z)
        atTop atBot :=
      tendsto_atBot_add_const_right _ (2 * eta * z)
        (tendsto_id.const_mul_atTop_of_neg hneg)
    convert hbase using 1
    funext R
    ring
  have hexp : Tendsto (fun R : ℝ => Real.exp (2 * eta * (z - R)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlinear
  have hden : Tendsto
      (fun R : ℝ => 1 + Real.exp (2 * eta * (z - R)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hnum : Tendsto (fun _ : ℝ => Real.exp (2 * eta * z)) atTop
      (nhds (Real.exp (2 * eta * z))) := tendsto_const_nhds
  unfold capWeight
  have hsimpa := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0); simp only [div_one] at hsimpa ⊢;
  exact hsimpa
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
/-- Full exponential integrability dominates every fixed logistic cap. -/
theorem capWeight_mul_sq_integrable_of_full
    {eta R : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Integrable (fun z => capWeight eta R z * |w z| ^ 2) := by
  refine hfull.mono'
    ((capWeight_continuous eta R).mul (hw.abs.pow 2)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (capWeight_pos eta R z).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capWeight_le_full eta R z) (sq_nonneg _)
/-- A uniform bound for the elementary cap energies implies integrability of
the full exponential energy. -/
theorem fullWeightedL2_integrable_of_uniform_cap
    {eta C : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hcap : ∀ n : ℕ,
      Integrable (fun z => capWeight eta (n : ℝ) z * |w z| ^ 2))
    (hbound : ∀ n : ℕ,
      (∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2) ≤ C) :
    Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2) := by
  let G : ℕ → ℝ → ℝ :=
    fun n z => capWeight eta (n : ℝ) z * |w z| ^ 2
  let F : ℝ → ℝ := fun z => Real.exp (2 * eta * z) * |w z| ^ 2
  have hGF : ∀ᵐ z : ℝ ∂volume,
      Tendsto (fun n => G n z) atTop (nhds (F z)) := by
    filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hweight := (capWeight_tendsto_full heta z).comp hnat
    simpa only [G, F, Function.comp_apply, sq_abs] using
      hweight.mul_const (w z ^ 2)
  have hGmeas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeight_continuous eta (n : ℝ)).mul
      (hw.abs.pow 2)).aestronglyMeasurable
  have hlintegral_le : ∀ n : ℕ,
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ z : ℝ, 0 ≤ G n z := fun z =>
      mul_nonneg (capWeight_pos eta (n : ℝ) z).le (sq_nonneg _)
    calc
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) =
          ∫⁻ z : ℝ, ENNReal.ofReal (G n z) ∂volume := by
        apply lintegral_congr
        intro z
        exact Real.enorm_of_nonneg (hnonneg z)
      _ = ENNReal.ofReal (∫ z : ℝ, G n z) :=
        (ofReal_integral_eq_lintegral_ofReal (hcap n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa [G] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  exact MeasureTheory.integrable_of_tendsto hGF hGmeas hliminf_ne
/-- The cap energies converge to the full exponential energy once the latter
is known finite. -/
theorem tentEnergy_mono_limit
    {eta : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Tendsto
      (fun n : ℕ => ∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2)
      atTop
      (nhds (∫ z : ℝ, Real.exp (2 * eta * z) * |w z| ^ 2)) := by
  apply integral_tendsto_of_tendsto_of_monotone
  · intro n
    exact capWeight_mul_sq_integrable_of_full hw hfull
  · exact hfull
  · filter_upwards with z
    intro n m hnm
    exact mul_le_mul_of_nonneg_right
      (capWeight_mono_R heta.le z (Nat.cast_le.mpr hnm)) (sq_nonneg _)
  · filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, sq_abs] using
      ((capWeight_tendsto_full heta z).comp hnat).mul_const
      (w z ^ 2)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted first derivative has exactly one exponential factor
in front of the raw derivative bracket. -/
theorem weightedPopulationX_eq_exp_mul_rawPopulationX
    (eta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    weightedPopulationX eta u U t x =
      Real.exp (eta * x) * rawPopulationX eta u U t x := by
  simp [weightedPopulationX, weightedPopulation,
    rawPopulationX]
  ring
/-- **Reduction, not the Henry closure.**  A uniform family of cap-energy
bounds for the raw first derivative gives square-integrability of the
already-conjugated field `weightedPopulationX`.

The cap hypothesis is intentionally stated for `rawPopulationX`.
Putting `weightedPopulationX` there would insert the exponential
weight twice and would prove a different, unnecessarily stronger claim. -/
theorem weightedPopulationX_sq_integrable_of_uniform_raw_cap
    {eta C t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta)
    (hraw_cont : Continuous (rawPopulationX eta u U t))
    (hcap : ∀ n : ℕ,
      Integrable (fun x =>
        capWeight eta (n : ℝ) x *
          |rawPopulationX eta u U t x| ^ 2))
    (hbound : ∀ n : ℕ,
      (∫ x : ℝ,
        capWeight eta (n : ℝ) x *
          |rawPopulationX eta u U t x| ^ 2) ≤ C) :
    Integrable (fun x =>
      (weightedPopulationX eta u U t x) ^ 2) := by
  have hfull : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |rawPopulationX eta u U t x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      heta hraw_cont hcap hbound
  refine hfull.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) *
      |rawPopulationX eta u U t x| ^ 2 =
    (weightedPopulationX eta u U t x) ^ 2
  rw [weightedPopulationX_eq_exp_mul_rawPopulationX,
    mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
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
/-- Strong continuity at the restart endpoint survives the moving spatial
translation. -/
theorem wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero
    (c : ℝ) (f : WholeLineBUC) (x : ℝ) :
    ContinuousAt (fun t : ℝ =>
      wholeLineCauchyMovingHeatBUCTotalVal c t f x) 0 := by
  have hpair : ContinuousAt (fun t : ℝ =>
      (wholeLineCauchyHeatBUCTotal t f, x + c * t)) 0 :=
    (wholeLineCauchyHeatBUCTotal_continuousAt_zero f).prodMk
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
  have heval : Continuous (fun z : WholeLineBUC × ℝ => z.1.1 z.2) := by
    fun_prop
  exact heval.continuousAt.comp hpair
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
/-- Two integrations by parts move the modified heat Hessian from the
Gaussian kernel onto a bounded `C2` input. -/
theorem wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    wholeLineCauchyHeatHessOp t f x =
      wholeLineCauchyHeatOp t (deriv (deriv f)) x := by
  calc
    wholeLineCauchyHeatHessOp t f x =
        wholeLineCauchyHeatGradOp t (deriv f) x :=
      wholeLineCauchyHeatHessOp_eq_gradOp_deriv
        ht hf hfd hfderiv hfdcont
    _ = wholeLineCauchyHeatOp t (deriv (deriv f)) x :=
      wholeLineCauchyHeatGradOp_eq_heatOp_deriv
        ht hfd hfdd hfdderiv hfddcont
/-- Moving-frame generator with all spatial derivatives transferred to the
input. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    {c : ℝ} {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    HasDerivAt (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x)
      (wholeLineCauchyHeatOp t (deriv (deriv f)) (x + c * t) +
        c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
        wholeLineCauchyHeatOp t f (x + c * t)) t := by
  refine (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C1
    ht hC hD hf hfd hfderiv hfdcont).congr_deriv ?_
  rw [wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    ht hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont]
/-- Measurability in the positive lag variable for the moving heat flow. -/
theorem wholeLineCauchyMovingHeatOp_aestronglyMeasurable
    {c x : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) volume := by
  let J : ℝ × ℝ → ℝ := fun q =>
    Real.exp (-q.1) * heatKernel q.1 (x + c * q.1 - q.2) * f q.2
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    have hker : AEStronglyMeasurable
        (fun q : ℝ × ℝ => heatKernel q.1 (x + c * q.1 - q.2))
        (volume.prod volume) := by
      unfold heatKernel
      fun_prop
    exact ((Real.continuous_exp.comp
      (continuous_fst.neg)).aestronglyMeasurable.mul hker) |>.mul
        (hf.comp continuous_snd).aestronglyMeasurable
  have hint : AEStronglyMeasurable
      (fun t : ℝ => ∫ y : ℝ, J (t, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have heq : (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) =
      fun t => ∫ y : ℝ, J (t, y) := by
    funext t
    unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
      modifiedSemigroup heatSemigroup
    dsimp [J]
    rw [show (fun y : ℝ => Real.exp (-t) *
        heatKernel t (x + c * t - y) * f y) =
      fun y => Real.exp (-t) *
        (heatKernel t (x + c * t - y) * f y) by
          funext y
          ring]
    rw [MeasureTheory.integral_const_mul]
  rw [heq]
  exact hint
/-- A bounded continuous source has an interval-integrable moving heat
history on every finite positive lag interval. -/
theorem wholeLineCauchyMovingHeatOp_intervalIntegrable
    {c t x M : ℝ} {f : ℝ → ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hf : Continuous f) (hfb : ∀ y, |f y| ≤ M) :
    IntervalIntegrable
      (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x) volume 0 t := by
  apply intervalIntegrable_of_aestronglyMeasurable_of_norm_le ht.le
    (wholeLineCauchyMovingHeatOp_aestronglyMeasurable hf)
  · intro r hr
    rw [Real.norm_eq_abs]
    exact wholeLineCauchyHeatOp_abs_bound_of_nonneg_time hfb hM
      hf.aestronglyMeasurable hr.1 (x + c * r)
/-- If a bounded `C2` profile solves the stationary equation for the moving
generator, differentiation of its moving heat orbit gives minus the moved
source. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    HasDerivAt (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x)
      (-wholeLineCauchyMovingHeatOp c t source x) t := by
  have hgen := wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    (c := c) (x := x)
    ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
  apply hgen.congr_deriv
  let z := x + c * t
  have hfdd_meas : AEStronglyMeasurable (deriv (deriv f)) volume :=
    hfddcont.aestronglyMeasurable
  have hfd_meas : AEStronglyMeasurable (deriv f) volume :=
    hfdcont.aestronglyMeasurable
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 (fun y => (hfderiv y).continuousAt)
  have hf_meas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  have hcfd : ∀ y, |c * deriv f y| ≤ |c| * D := by
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfd y) (abs_nonneg c)
  have hcfd_meas : AEStronglyMeasurable (fun y => c * deriv f y) volume :=
    hfd_meas.const_mul c
  have hsum : ∀ y,
      |deriv (deriv f) y + c * deriv f y| ≤ E + |c| * D := by
    intro y
    exact (abs_add_le _ _).trans (add_le_add (hfdd y) (hcfd y))
  have hsum_meas : AEStronglyMeasurable
      (fun y => deriv (deriv f) y + c * deriv f y) volume :=
    hfdd_meas.add hcfd_meas
  have hadd := modifiedSemigroup_add_bounded hfdd hcfd
    hfdd_meas hcfd_meas ht z
  have hsub := modifiedSemigroup_sub_bounded hsum hf
    hsum_meas hf_meas ht z
  have hcmul := modifiedSemigroup_const_mul c (deriv f) t z
  have hpoint : (fun y =>
      deriv (deriv f) y + c * deriv f y - f y) = fun y => -source y := by
    funext y
    exact hbalance y
  unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
  rw [← hcmul, ← hadd, ← hsub, hpoint, modifiedSemigroup_neg]
/-- Actual stationary mild identity for the moving generator `dxx+c*dx-I`.
The time integral is written in lag variables, so the only endpoint issue is
the BUC strong continuity of the homogeneous orbit at lag zero. -/
theorem wholeLine_stationary_mild_identity_of_bounded_C2
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hfunif : UniformContinuous f)
    (hsource_cont : Continuous source)
    (hsource_bound : ∀ y, |source y| ≤ M)
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    f x = wholeLineCauchyMovingHeatOp c t f x +
      ∫ r in (0 : ℝ)..t, wholeLineCauchyMovingHeatOp c r source x := by
  let fBUC : WholeLineBUC := wholeLineBUCOfUniformBound f hfunif C hf
  let path : ℝ → ℝ := fun r => wholeLineCauchyMovingHeatOp c r f x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineCauchyMovingHeatOp c r source x
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt path (-sourcePath r) r := by
    intro r hr
    exact wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
      hr.1 hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont hbalance
  have hint : IntervalIntegrable (fun r => -sourcePath r) volume 0 t :=
    (wholeLineCauchyMovingHeatOp_intervalIntegrable ht hM
      hsource_cont hsource_bound).neg
  have hzero : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    have htotal : Tendsto
        (fun r : ℝ => wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (wholeLineCauchyMovingHeatBUCTotalVal c 0 fBUC x)) :=
      (wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero c fBUC x).continuousWithinAt
    have heq : path =ᶠ[𝓝[>] (0 : ℝ)] fun r =>
        wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (wholeLineCauchyMovingHeatBUCTotalVal_of_pos hr fBUC x).symm
    simpa [path, fBUC] using htotal.congr' heq.symm
  have htend : Tendsto path (𝓝[<] t)
      (𝓝 (wholeLineCauchyMovingHeatOp c t f x)) := by
    have hcont : ContinuousAt path t := by
      simpa [path] using
        (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
          (x := x) ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
          hbalance).continuousAt
    exact hcont.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    ht hderiv hint hzero htend
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [path, sourcePath] at hftc
  linarith
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
/-- Traveling-wave specialization of the actual stationary mild identity.
The remaining hypotheses are precisely global bounds and continuity of the
second derivative/source needed to justify the whole-line Gaussian FTC; the
stationary equation itself is discharged by `Chemotaxis.Paper1.IsTravelingWave.ode_U`. -/
theorem IsTravelingWave.stationary_mild_identity
    (p : CMParams) {c t x D E M : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V))
    (hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ M) :
    U x = wholeLineCauchyMovingHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        wholeLineCauchyMovingHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
  have hC : 0 ≤ MChi p :=
    le_trans (hbound.pos 0).le (hbound.le_MChi 0)
  apply wholeLine_stationary_mild_identity_of_bounded_C2
    ht hC hD hM (fun y => by
      rw [abs_of_pos (hbound.pos y)]
      exact hbound.le_MChi y)
    hUd hUdd
    (fun y => (hreg.U_diff y).hasDerivAt)
    (fun y => (hreg.deriv_U_diff y).hasDerivAt)
    hreg.deriv_U_cont hUddcont
    (travelingWave_U_uniformContinuous hTW hreg.U_cont)
    hsource_cont hsource_bound
  intro y
  have hbal := wholeLineTravelingWave_movingGenerator_balance
    p hTW (x := y)
  linarith
/-- Moving heat applied to the stationary shifted source splits into the
kernel-gradient flux leg and the shifted reaction leg. -/
theorem wholeLineTravelingWaveShiftedSource_movingHeat_eq
    (p : CMParams) {c t x F D R : ℝ} {U V : ℝ → ℝ}
    (ht : 0 < t)
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ D)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U)) :
    movingFrameHeatOp c t
        (wholeLineTravelingWaveShiftedSource p U V) x =
      (-p.χ) * movingFrameHeatGradOp c t
        (wholeLineTravelingWaveFlux p U V) x +
      movingFrameHeatOp c t
        (wholeLineCauchyShiftedReaction p U) x := by
  let z := x + c * t
  have hscaled : ∀ y,
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| ≤ |p.χ| * D := by
    intro y
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ)
  have hscaled_meas : AEStronglyMeasurable
      (fun y => -p.χ * deriv (wholeLineTravelingWaveFlux p U V) y) volume :=
    hfluxd_cont.aestronglyMeasurable.const_mul (-p.χ)
  have hreact_meas : AEStronglyMeasurable
      (wholeLineCauchyShiftedReaction p U) volume :=
    hreact_cont.aestronglyMeasurable
  have hadd := modifiedSemigroup_add_bounded hscaled hreact
    hscaled_meas hreact_meas ht z
  have hcmul := modifiedSemigroup_const_mul (-p.χ)
    (deriv (wholeLineTravelingWaveFlux p U V)) t z
  have hgrad := wholeLineCauchyHeatGradOp_eq_heatOp_deriv
    (x := z) ht hflux hfluxd hflux_has hfluxd_cont
  unfold movingFrameHeatOp movingFrameHeatGradOp
    wholeLineTravelingWaveShiftedSource wholeLineCauchyHeatOp at *
  rw [hadd, hcmul, ← hgrad]
/-- Stationary traveling-wave mild formula in the same divergence/value
splitting used by the canonical Cauchy restart. -/
theorem IsTravelingWave.stationary_divergence_mild_identity
    (p : CMParams) {c t x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    U x = movingFrameHeatOp c t U x +
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
  have hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V) := by
    unfold wholeLineTravelingWaveShiftedSource
    exact (hfluxd_cont.const_mul (-p.χ)).add hreact_cont
  have hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ |p.χ| * FD + R := by
    intro y
    unfold wholeLineTravelingWaveShiftedSource
    calc
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y +
          wholeLineCauchyShiftedReaction p U y| ≤
        |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| +
          |wholeLineCauchyShiftedReaction p U y| := abs_add_le _ _
      _ ≤ |p.χ| * FD + R := by
        rw [abs_mul, abs_neg]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ))
          (hreact y)
  have hvalue := IsTravelingWave.stationary_mild_identity p hTW hbound hreg ht hD
    (add_nonneg (mul_nonneg (abs_nonneg p.χ) hFD) hR)
    hUd hUdd hUddcont hsource_cont hsource_bound (x := x)
  have hreact_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatOp c r
        (wholeLineCauchyShiftedReaction p U) x) volume 0 t := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
      ht hR hreact_cont hreact
  have hsplit :
      (∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x) =
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
    calc
      _ = ∫ r in (0 : ℝ)..t,
          ((-p.χ) * movingFrameHeatGradOp c r
              (wholeLineTravelingWaveFlux p U V) x +
            movingFrameHeatOp c r
              (wholeLineCauchyShiftedReaction p U) x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with r hr
        rw [Set.uIoc_of_le ht.le] at hr
        exact wholeLineTravelingWaveShiftedSource_movingHeat_eq
          p hr.1 hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      _ = _ := by
        rw [intervalIntegral.integral_add (hgrad_int.const_mul (-p.χ))
          hreact_int, intervalIntegral.integral_const_mul]
  have hvalue' : U x = movingFrameHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
    simpa [wholeLineCauchyMovingHeatOp, movingFrameHeatOp] using hvalue
  rw [hsplit] at hvalue'
  simpa [add_assoc] using hvalue'
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The weighted closeness integral is exactly the square integral of the
formal weighted population perturbation. -/
theorem weightedPopulation_sq_integrable_of_weighted_difference
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x =>
      (weightedPopulation eta u U t x) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u t x - U x| ^ 2 =
    (Real.exp (eta * x) * (u t x - U x)) ^ 2
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- At every nonnegative time, the canonical global BUC slice is exactly the
canonical fixed point on its preferred segment, evaluated at the preferred
local time. -/
theorem wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ} (ht : 0 ≤ t) :
    wholeLineCauchyGlobalBUC p u₀ t =
      wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalDatum p u₀
          (wholeLineCauchyGlobalIndex p u₀ t))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalLocalTime p u₀ t,
          wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
          (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩ := by
  simpa [wholeLineCauchyGlobalSegment] using
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
/-- Function-valued population version of
`wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime`. -/
theorem wholeLineCauchyGlobalU_eq_fixedPoint_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {t : ℝ} (ht : 0 ≤ t) :
    wholeLineCauchyGlobalU p u₀ t =
      (wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalDatum p u₀
          (wholeLineCauchyGlobalIndex p u₀ t))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalLocalTime p u₀ t,
          wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
          (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩).1 := by
  funext x
  simpa [wholeLineCauchyGlobalU] using congrArg
    (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_fixedPoint_localTime p u₀ ht)
/-- Exact moving-frame chart at a positive global time.  The fixed point is
read at the preferred local time.  The spatial argument is shifted by the
global segment base time, so its local moving coordinate lands at the same
laboratory point as the global moving coordinate. -/
theorem wholeLineCauchyGlobal_coMoving_eq_fixedPointCoMoving_localTime
    (p : CMParams) (u₀ : WholeLineBUC) {c t : ℝ} (ht : 0 < t) :
    coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      fun x =>
        wholeLineCauchyBUCMildFixedPointCoMovingPath p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          (wholeLineCauchyGlobalDatum p u₀
            (wholeLineCauchyGlobalIndex p u₀ t))
          (wholeLineCauchyGlobalSegmentTime_rate p u₀) c
          (wholeLineCauchyGlobalLocalTime p u₀ t)
          (x + c * ((wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
            wholeLineCauchyGlobalStep p u₀)) := by
  funext x
  have hq : wholeLineCauchyGlobalLocalTime p u₀ t ∈
      Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨(wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le⟩
  rw [wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem
    p (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalDatum p u₀
        (wholeLineCauchyGlobalIndex p u₀ t))
      (wholeLineCauchyGlobalSegmentTime_rate p u₀) c
      (wholeLineCauchyGlobalLocalTime p u₀ t) _ hq]
  unfold coMovingPath
  rw [wholeLineCauchyGlobalU_eq_fixedPoint_localTime p u₀ ht.le]
  unfold wholeLineCauchyGlobalLocalTime
  have hcoord :
      x + c * t =
        x + c * ((wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
          wholeLineCauchyGlobalStep p u₀) +
          c * (t - (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
            wholeLineCauchyGlobalStep p u₀) := by
    ring
  rw [hcoord]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniformly bounded `L²` representatives of the cap-conjugated raw spatial
derivative produce the genuine exponentially weighted `hWx2`.  The cap is
applied before exponential exhaustion, so the exponential weight is inserted
exactly once. -/
theorem weightedPopulationX_sq_integrable_of_uniform_cap_representatives
    {eta B c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta) (hB : 0 ≤ B)
    (hraw_cont : Continuous
      (rawPopulationX eta (coMovingPath c u) U t))
    (hrep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (n : ℝ) x *
          rawPopulationX eta (coMovingPath c u) U t x) ∧
      ‖Z‖ ≤ B) :
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2)
      volume := by
  refine weightedPopulationX_sq_integrable_of_uniform_raw_cap
    (eta := eta) (C := B ^ 2) (t := t)
    (u := coMovingPath c u) (U := U)
    heta hraw_cont ?_ ?_
  · intro n
    obtain ⟨Z, hZrep, _hZnorm⟩ := hrep n
    have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
    refine hZsq.congr ?_
    filter_upwards [hZrep] with x hx
    rw [hx, capWeightSqrt_mul_sq_eq]
  · intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hrep n
    have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
      Z Z hZrep hZrep
    rw [real_inner_self_eq_norm_sq] at hinner
    have hnorm :
        (∫ x : ℝ, capWeight eta (n : ℝ) x *
          |rawPopulationX eta (coMovingPath c u) U t x| ^ 2) =
          ‖Z‖ ^ 2 := by
      calc
        (∫ x : ℝ, capWeight eta (n : ℝ) x *
            |rawPopulationX eta (coMovingPath c u) U t x| ^ 2) =
            ∫ x : ℝ,
              (capWeightSqrt eta (n : ℝ) x *
                rawPopulationX eta (coMovingPath c u) U t x) *
              (capWeightSqrt eta (n : ℝ) x *
                rawPopulationX eta (coMovingPath c u) U t x) := by
          apply integral_congr_ae
          filter_upwards with x
          simpa only [pow_two] using
            (capWeightSqrt_mul_sq_eq eta (n : ℝ) x
              (rawPopulationX eta (coMovingPath c u) U t x)).symm
        _ = ‖Z‖ ^ 2 := hinner
    rw [hnorm]
    exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineTranslatedProfileTrajectoryFrom_apply
    {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c a : ℝ)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a z).1 x =
      U (x - c * (a + z.1)) :=
  rfl
/-- The translated traveling-wave profile is a fixed point of the actual
clamped BUC mild map on every finite restart window.  The source bounds below
are exactly those consumed by the already proved stationary divergence mild
identity; in particular, this statement assumes no weighted spatial
derivative of the Cauchy solution. -/
theorem IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
    (p : CMParams) {M T c a D E F FD R : ℝ}
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hT : 0 ≤ T) (hMChiM : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    let hUM : ∀ x, |U x| ≤ M := fun x => by
      rw [abs_of_pos (hTW.U_pos x)]
      exact (hbound.le_MChi x).trans hMChiM
    let u₀ := wholeLineTranslatedProfileBUC
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    let W := wholeLineTranslatedProfileTrajectoryFrom hT
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    IsFixedPt (wholeLineCauchyBUCMildMap p
      (zero_le_one.trans
        ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM))
      hT u₀) W := by
  dsimp only
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM
  have hM : 0 ≤ M := zero_le_one.trans hM1
  have hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  apply wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
    p hM hT U (travelingWave_U_uniformContinuous hTW hreg.U_cont)
      hUIcc c a
  intro t ht x
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have hstat := IsTravelingWave.stationary_divergence_mild_identity
    p hTW hbound hreg ht hD hFD hR hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      (hgrad_int t ht x)
  have hsimpa := hstat; simp only [hVEq, neg_mul] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Two-term cap-weighted `L²` lift. -/
theorem capWeighted_twoTerm_l2_bounded
    {eta R Cq C0 : ℝ} (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0)
    {q d out : ℝ → ℝ}
    (hout_cont : Continuous out)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hd : Integrable (fun x => capWeight eta R x * |d x| ^ 2))
    (hpoint : ∀ x, |out x| ≤ Cq * |q x| + C0 * |d x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
  let qw : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  let dw : ℝ → ℝ := fun x => capWeightSqrt eta R x * d x
  let ow : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hqw : Integrable (fun x => qw x ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    dsimp [qw]
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hdw : Integrable (fun x => dw x ^ 2) := by
    refine hd.congr (Eventually.of_forall fun x => ?_)
    dsimp [dw]
    exact (capWeightSqrt_mul_sq_eq eta R x (d x)).symm
  have how_cont : Continuous ow := by
    dsimp [ow]
    exact (capWeightSqrt_continuous eta R).mul hout_cont
  have hpoint_w : ∀ x,
      |ow x| ≤ Cq * |qw x| + C0 * |dw x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    dsimp [ow, qw, dw]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hw,
      abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤
          capWeightSqrt eta R x * (Cq * |q x| + C0 * |d x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = Cq * (capWeightSqrt eta R x * |q x|) +
          C0 * (capWeightSqrt eta R x * |d x|) := by ring
  have hpoint_sq : ∀ x, ow x ^ 2 ≤
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
    intro x
    have hrhs : 0 ≤ Cq * |qw x| + C0 * |dw x| :=
      add_nonneg (mul_nonneg hCq (abs_nonneg _))
        (mul_nonneg hC0 (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs).2 (hpoint_w x)
    calc
      ow x ^ 2 = |ow x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cq * |qw x| + C0 * |dw x|) ^ 2 := hs
      _ ≤ 2 * ((Cq * |qw x|) ^ 2 + (C0 * |dw x|) ^ 2) := add_sq_le
      _ = 2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdom : Integrable (fun x =>
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
    (hqw.const_mul (2 * Cq ^ 2)).add (hdw.const_mul (2 * C0 ^ 2))
  have how : Integrable (fun x => ow x ^ 2) := by
    refine Integrable.mono' hdom (how_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  have hqw_eq : (∫ x : ℝ, qw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |q x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (q x)
  have hdw_eq : (∫ x : ℝ, dw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨by simpa only [ow] using how, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, ow x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ,
        (2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
      integral_mono how hdom hpoint_sq
    _ = 2 * Cq ^ 2 * (∫ x : ℝ, qw x ^ 2) +
          2 * C0 ^ 2 * (∫ x : ℝ, dw x ^ 2) := by
      rw [integral_add (hqw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
      rw [hqw_eq, hdw_eq]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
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
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-`L²` bound uniform over the concrete BUC Picard iterates passes to
the canonical fixed point by pointwise convergence and Fatou.  No claim that
BUC convergence itself implies weighted `L²` convergence is used. -/
theorem exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
    (p : CMParams) {M T eta R c B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (W : WholeLineBUCTrajectory T) (z : Set.Icc (0 : ℝ) T)
    (hpicard_sq : ∀ n, Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) volume)
    (hpicard_bound : ∀ n, (∫ x : ℝ,
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ B := by
  have _ := heta
  let Φ := wholeLineCauchyBUCMildMap p hM hT u₀
  let P := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let G : ℕ → ℝ → ℝ := fun n x =>
    capWeightSqrt eta R x *
      (((Φ^[n]) W z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  let f : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x *
      ((P z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact (((capWeightSqrt_continuous eta R).mul
      (((((Φ^[n]) W z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  have hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x)) := by
    intro x
    have htraj : Tendsto (fun n => (Φ^[n]) W) atTop (nhds P) := by
      simpa only [Φ, P, wholeLineCauchyBUCMildFixedPoint] using
        (wholeLineCauchyBUCMildMap_contracting
          p hM hT u₀ hsmall).tendsto_iterate_fixedPoint W
    have hslice : Tendsto (fun n => ((Φ^[n]) W) z) atTop (nhds (P z)) :=
      (ContinuousEvalConst.continuous_eval_const z).continuousAt.tendsto.comp
        htraj
    have hpoint : Tendsto
        (fun n => (((Φ^[n]) W z).1 (x + c * z.1))) atTop
        (nhds ((P z).1 (x + c * z.1))) :=
      (wholeLineBUCEvalCLM
        (x + c * z.1)).continuous.continuousAt.tendsto.comp
        hslice
    exact (tendsto_const_nhds.mul
      (hpoint.sub tendsto_const_nhds))
  have hfatou := integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    hG_meas (by simpa only [G] using hpicard_sq)
      (by simpa only [G] using hpicard_bound) hconv
  have hf_meas : AEStronglyMeasurable f volume := by
    exact (((capWeightSqrt_continuous eta R).mul
      ((((P z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  let Z := wholeLineRealL2OfSqIntegrable f hf_meas hfatou.1
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hfatou.1, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq f hf_meas hfatou.1
  have hsq : ‖Z‖ ^ 2 ≤ B ^ 2 := hnormsq.le.trans hfatou.2
  dsimp only [f, P] at *
  nlinarith [norm_nonneg Z]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Shifting an exact cap-weighted `L²` profile costs only the uniform
exponential ratio factor.  This estimate is independent of the cap radius. -/
theorem capWeight_shift_sq_integrable_and_integral_le
    {eta R d : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |f (x + d)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) ≤
        Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let base : ℝ → ℝ := fun x => capWeight eta R x * |f x| ^ 2
  let shiftedWeight : ℝ → ℝ := fun y =>
    capWeight eta R (y - d) * |f y| ^ 2
  let major : ℝ → ℝ := fun y =>
    Real.exp (2 * eta * |d|) * base y
  have hpoint : ∀ y, shiftedWeight y ≤ major y := by
    intro y
    have hcap := capWeight_le_exp_abs_mul heta R (y - d) y
    have habs : |(y - d) - y| = |d| := by
      rw [show (y - d) - y = -d by ring, abs_neg]
    rw [habs] at hcap
    dsimp only [shiftedWeight, major, base]
    calc
      capWeight eta R (y - d) * |f y| ^ 2 ≤
          (Real.exp (2 * eta * |d|) * capWeight eta R y) *
            |f y| ^ 2 :=
        mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = Real.exp (2 * eta * |d|) *
          (capWeight eta R y * |f y| ^ 2) := by ring
  have hmajor : Integrable major := by
    simpa only [major, base] using
      hint.const_mul (Real.exp (2 * eta * |d|))
  have hshiftedMeas : AEStronglyMeasurable shiftedWeight volume := by
    dsimp only [shiftedWeight]
    exact (((capWeight_continuous eta R).comp
      (continuous_id.sub continuous_const)).mul
        (hf.abs.pow 2)).aestronglyMeasurable
  have hshifted : Integrable shiftedWeight := by
    refine Integrable.mono' hmajor hshiftedMeas ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R (y - d)).le (sq_nonneg _))]
      exact hpoint y
  have htarget : Integrable (fun x : ℝ =>
      capWeight eta R x * |f (x + d)| ^ 2) := by
    have hcomp := hshifted.comp_add_right d
    simpa only [shiftedWeight, add_sub_cancel_right] using hcomp
  refine ⟨htarget, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) =
        ∫ y : ℝ, shiftedWeight y := by
      have htrans := integral_add_right_eq_self (μ := volume) shiftedWeight d
      simpa only [shiftedWeight, add_sub_cancel_right] using htrans
    _ ≤ ∫ y : ℝ, major y := integral_mono hshifted hmajor hpoint
    _ = Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
      rw [integral_const_mul]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_spatialDifferenceQuotient_integrable_of_value
    {eta R h : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ∧
      (∫ x : ℝ,
          capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ≤
        2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
  have _ := hh
  have hshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta hw hvalue
  let q : ℝ → ℝ := fun x => w (x + h)
  let d : ℝ → ℝ := w
  let out : ℝ → ℝ := spatialDifferenceQuotient h w
  have hhinv : 0 ≤ |h⁻¹| := abs_nonneg _
  have hout_cont : Continuous out := by
    dsimp [out, spatialDifferenceQuotient]
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hpoint : ∀ x, |out x| ≤ |h⁻¹| * |q x| + |h⁻¹| * |d x| := by
    intro x
    dsimp [out, q, d, spatialDifferenceQuotient]
    rw [div_eq_mul_inv, abs_mul]
    calc
      |w (x + h) - w x| * |h⁻¹| ≤
          (|w (x + h)| + |w x|) * |h⁻¹| :=
        mul_le_mul_of_nonneg_right (abs_sub _ _ ) (abs_nonneg _)
      _ = |h⁻¹| * |w (x + h)| + |h⁻¹| * |w x| := by ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) hhinv hhinv hout_cont
    (by simpa only [q] using hshift.1)
    (by simpa only [d] using hvalue) hpoint
  have hout : Integrable (fun x : ℝ =>
      capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) =
        ∫ x : ℝ,
          (capWeightSqrt eta R x * spatialDifferenceQuotient h w x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (capWeightSqrt_mul_sq_eq eta R x
          (spatialDifferenceQuotient h w x)).symm
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |w (x + h)| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      simpa only [out, q, d] using hcore.2
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hshift.2
          (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
    _ = 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- An exact cap-weighted value bound and quotient bound assemble into an
honest `L²` representative of the conjugated raw quotient. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2
    {eta R h B0 B1 : ℝ}
    (heta : 0 ≤ eta) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2)
    (hquot : Integrable (fun x : ℝ => capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2))
    (hquot_bound : (∫ x : ℝ, capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 + B1 := by
  let g0 : ℝ → ℝ := fun x => capWeightSqrt eta R x * w x
  let g1 : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    spatialDifferenceQuotient h w x
  have hg0_cont : Continuous g0 := by
    exact (capWeightSqrt_continuous eta R).mul hw
  have hq_cont : Continuous (spatialDifferenceQuotient h w) := by
    unfold spatialDifferenceQuotient
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hg1_cont : Continuous g1 :=
    (capWeightSqrt_continuous eta R).mul hq_cont
  have hg0_sq : Integrable (fun x : ℝ => g0 x ^ 2) := by
    refine hvalue.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x (w x)).symm
  have hg1_sq : Integrable (fun x : ℝ => g1 x ^ 2) := by
    refine hquot.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)).symm
  let Z0 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g0 hg0_cont.aestronglyMeasurable hg0_sq
  let Z1 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_rep : ((Z0 : ℝ → ℝ) =ᵐ[volume] g0) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_rep : ((Z1 : ℝ → ℝ) =ᵐ[volume] g1) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm_sq : ‖Z0‖ ^ 2 = ∫ x : ℝ, g0 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_norm_sq : ‖Z1‖ ^ 2 = ∫ x : ℝ, g1 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm : ‖Z0‖ ≤ B0 := by
    apply (sq_le_sq₀ (norm_nonneg Z0) hB0).mp
    rw [hZ0_norm_sq]
    calc
      (∫ x : ℝ, g0 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x (w x)
      _ ≤ B0 ^ 2 := hvalue_bound
  have hZ1_norm : ‖Z1‖ ≤ B1 := by
    apply (sq_le_sq₀ (norm_nonneg Z1) hB1).mp
    rw [hZ1_norm_sq]
    calc
      (∫ x : ℝ, g1 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x
            (spatialDifferenceQuotient h w x)
      _ ≤ B1 ^ 2 := hquot_bound
  let Z : WholeLineRealL2 := eta • Z0 + Z1
  refine ⟨Z, ?_, ?_⟩
  · have hsmul : (((eta • Z0 : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => eta * Z0 x) := by
      exact Lp.coeFn_smul eta Z0
    have hadd : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (eta • Z0) x + Z1 x) := by
      exact Lp.coeFn_add (eta • Z0) Z1
    filter_upwards [hsmul, hadd, hZ0_rep, hZ1_rep]
      with x hsmulx haddx h0 h1
    rw [haddx, hsmulx, h0, h1]
    dsimp only [g0, g1]
    ring
  · calc
      ‖Z‖ ≤ ‖eta • Z0‖ + ‖Z1‖ := by
        simpa only [Z] using norm_add_le (eta • Z0) Z1
      _ = eta * ‖Z0‖ + ‖Z1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg heta]
      _ ≤ eta * B0 + B1 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ0_norm heta) hZ1_norm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- An `L²` representative of a cap-weighted difference recovers both
the raw weighted-square integrability and its scalar energy bound. -/
theorem capEnergy_of_wholeLineRealL2_rep
    {eta R B : ℝ} {d : ℝ → ℝ} (hB : 0 ≤ B)
    (Z : WholeLineRealL2)
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume]
      fun x => capWeightSqrt eta R x * d x))
    (hZnorm : ‖Z‖ ≤ B) :
    Integrable (fun x : ℝ => capWeight eta R x * |d x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) ≤ B ^ 2 := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hcap : Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x * d x) ^ 2) volume := by
    refine hZsq.congr ?_
    filter_upwards [hrep] with x hx
    rw [hx]
  have hweighted : Integrable (fun x : ℝ =>
      capWeight eta R x * |d x| ^ 2) volume := by
    refine hcap.congr (ae_of_all _ ?_)
    intro x
    exact capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨hweighted, ?_⟩
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  have heq : (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) = ‖Z‖ ^ 2 := by
    rw [← hinner]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simpa only [pow_two] using
        (capWeightSqrt_mul_sq_eq eta R x (d x)).symm)
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-weighted value bound produces an honest `L²` representative of the
conjugated raw spatial quotient at every fixed nonzero step.  The displayed
constant may depend on the step, but is independent of the cap radius. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
    {eta R h B0 : ℝ}
    (heta : 0 ≤ eta) (hh : h ≠ 0) (hB0 : 0 ≤ B0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * B0 := by
  let C : ℝ :=
    2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)
  let B1 : ℝ := Real.sqrt C * B0
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (Real.sqrt_nonneg C) hB0
  have hquot := capWeight_spatialDifferenceQuotient_integrable_of_value
    heta hh hw hvalue
  have hquot_bound :
      (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h w x| ^ 2) ≤
          C * ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
            simpa only [C] using hquot.2
      _ ≤ C * B0 ^ 2 :=
        mul_le_mul_of_nonneg_left hvalue_bound hC
      _ = B1 ^ 2 := by
        dsimp only [B1]
        rw [mul_pow, Real.sq_sqrt hC]
  simpa only [B1, C] using
    exists_capWeighted_rawSpatialDifferenceQuotientL2
      heta hB0 hB1 hw hvalue hvalue_bound hquot.1 hquot_bound
end Chemotaxis.Paper1
end
end

section
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A spatial difference quotient converges to the classical derivative as
the nonzero step tends to zero. -/
theorem spatialDifferenceQuotient_tendsto_deriv
    {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun h : ℝ => spatialDifferenceQuotient h f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
  simpa only [spatialDifferenceQuotient, div_eq_mul_inv, smul_eq_mul,
    mul_comm] using hf.tendsto_slope_zero
/-- The conjugated raw quotient converges to `eta*f + f'` pointwise. -/
theorem rawSpatialDifferenceQuotient_tendsto
    {f : ℝ → ℝ} {x d eta : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun h : ℝ => rawSpatialDifferenceQuotient eta h f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (eta * f x + d)) := by
  simpa only [rawSpatialDifferenceQuotient] using
    tendsto_const_nhds.add (spatialDifferenceQuotient_tendsto_deriv hf)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive-gap Gamma mass of the common cap kernel tends to zero as
the artificial time-damping rate tends to infinity. -/
theorem tendsto_capMildDampedKernelMass_atTop_zero
    (C : ℝ) :
    Tendsto
      (fun lambda : ℝ =>
        Chemotaxis.PDE.restartedKernelMassPositive C (1 / 2 : ℝ) lambda)
      atTop (nhds 0) := by
  have hinv : Tendsto (fun lambda : ℝ => 1 / lambda) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun lambda : ℝ => lambda⁻¹) atTop (nhds 0))
  have hrpow : Tendsto (fun lambda : ℝ => lambda ^ (-(1 / 2 : ℝ)))
      atTop (nhds 0) := by
    simpa only using tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))
  have hconst : Tendsto (fun _ : ℝ => C) atTop (nhds C) :=
    tendsto_const_nhds
  unfold Chemotaxis.PDE.restartedKernelMassPositive
  simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    zero_add, zero_mul, add_zero, mul_zero] using
    (hconst.mul
      (hinv.add (hrpow.mul_const (Real.Gamma (1 / 2 : ℝ)))))
/-- A positive artificial damping rate can always be chosen so that the
common cap-kernel mass is strictly below one. -/
theorem exists_pos_capMildDampedKernelMass_lt_one
    (C : ℝ) :
    ∃ lambda : ℝ, 0 < lambda ∧
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 := by
  have hlim := tendsto_capMildDampedKernelMass_atTop_zero C
  have hlt : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 :=
    (tendsto_order.1 hlim).2 _ zero_lt_one
  have hboth : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
          C (1 / 2 : ℝ) lambda < 1 ∧ 0 < lambda :=
    hlt.and (eventually_gt_atTop (0 : ℝ))
  rcases hboth.exists with ⟨lambda, hlambda, hpos⟩
  exact ⟨lambda, hpos, hlambda⟩
/-- At a fixed cap, the damped Picard family passes to the canonical BUC
fixed point with the same explicit exponentially growing radius. -/
theorem exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
    (p : CMParams) {M T eta R c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ capMildDampedBallRadius p M T eta c B₀ lambda *
        Real.exp (lambda * z.1) := by
  rcases
      exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
        p hM hT heta heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hdata_meas hdata_cap hdata_energy with
    ⟨B, hBdef, _hB₀B, hB, hpicard⟩
  let Bz : ℝ := B * Real.exp (lambda * z.1)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hB (Real.exp_nonneg _)
  have hpicard_energy : ∀ n : ℕ,
      Integrable (fun x : ℝ =>
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ∧
      (∫ x : ℝ,
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Zn, hZnrep, hZnnorm⟩ := hpicard n z
    have hraw := capEnergy_of_wholeLineRealL2_rep hBz Zn hZnrep hZnnorm
    constructor
    · refine hraw.1.congr (ae_of_all _ ?_)
      intro x
      exact (capWeightSqrt_mul_sq_eq eta R x
        ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
          (x + c * z.1) - (W z).1 (x + c * z.1))).symm
    · calc
        (∫ x : ℝ,
          (capWeightSqrt eta R x *
            ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) -
              (W z).1 (x + c * z.1))) ^ 2) =
            ∫ x : ℝ, capWeight eta R x *
              |(wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                  (x + c * z.1) -
                (W z).1 (x + c * z.1)| ^ 2 := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x =>
            capWeightSqrt_mul_sq_eq eta R x
              ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) - (W z).1 (x + c * z.1)))
        _ ≤ Bz ^ 2 := hraw.2
  have hlimit :=
    exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
      p hM hT heta hBz u₀₂ hsmall W z
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).1)
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).2)
  simpa only [Bz, hBdef] using hlimit
/-- Monotone cap exhaustion upgrades the finite-cap damped estimate to the
exact exponential weight, quantitatively and at every slice of the restart
window. -/
theorem coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
    (p : CMParams) {M T eta c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ≤
        (capMildDampedBallRadius p M T eta c B₀ lambda *
          Real.exp (lambda * z.1)) ^ 2 := by
  let D : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let Bz : ℝ := D * Real.exp (lambda * z.1)
  have hD : 0 ≤ D := by
    dsimp only [D, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hD (Real.exp_nonneg _)
  let w : ℝ → ℝ := fun x =>
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
        (x + c * z.1) -
      (W z).1 (x + c * z.1)
  have hw : Continuous w := by
    dsimp only [w]
    exact ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1.continuous.comp
      (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp (continuous_id.add continuous_const))
  have hdata_cont : Continuous (fun y : ℝ => u₀₂.1 y - u₀₁.1 y) :=
    u₀₂.1.continuous.sub u₀₁.1.continuous
  have hcap_rep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (n : ℝ) x * w x) ∧ ‖Z‖ ≤ Bz := by
    intro n
    have hdata_cap : Integrable (fun y : ℝ =>
        capWeight eta (n : ℝ) y * |u₀₂.1 y - u₀₁.1 y| ^ 2) :=
      capWeight_mul_sq_integrable_of_full hdata_cont hdata_full
    have hdata_cap_energy :
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
          |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2 := by
      calc
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
            |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤
            ∫ y : ℝ, Real.exp (2 * eta * y) *
              |u₀₂.1 y - u₀₁.1 y| ^ 2 := by
          apply integral_mono hdata_cap hdata_full
          intro y
          exact mul_le_mul_of_nonneg_right
            (capWeight_le_full eta (n : ℝ) y) (sq_nonneg _)
        _ ≤ B₀ ^ 2 := hdata_energy
    simpa only [w, Bz, D] using
      exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
        p hM hT heta.le heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hsmall hdata_cont.measurable hdata_cap hdata_cap_energy z
  have hcap_int : ∀ n : ℕ,
      Integrable (fun x : ℝ => capWeight eta (n : ℝ) x * |w x| ^ 2) := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).1
  have hcap_bound : ∀ n : ℕ,
      (∫ x : ℝ, capWeight eta (n : ℝ) x * |w x| ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).2
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := Bz ^ 2) heta hw hcap_int hcap_bound
  change Integrable (fun x : ℝ => Real.exp (2 * eta * x) * |w x| ^ 2) ∧
    (∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2) ≤ Bz ^ 2
  refine ⟨hfull, ?_⟩
  exact le_of_tendsto (tentEnergy_mono_limit heta hw hfull)
    (Eventually.of_forall hcap_bound)
/-- Fully discharged finite-horizon exact-weight H0 propagation.  The
artificial damping rate and the resulting uniform radius are constructed
internally, so no weighted closed-ball or cap-kernel smallness assumption is
left in the interface. -/
theorem exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
    (p : CMParams) {M T eta c B₀ : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1)| ^ 2) ∧
        (∫ x : ℝ, Real.exp (2 * eta * x) *
          |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1)| ^ 2) ≤ B ^ 2 := by
  let C : ℝ := capMildKernelCommonConstant p M eta c T
  rcases exists_pos_capMildDampedKernelMass_lt_one C with
    ⟨lambda, hlambda, hqC⟩
  have hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1 := by
    simpa only [C] using hqC
  let D : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let B : ℝ := D * Real.exp (lambda * T)
  have hD : 0 ≤ D := by
    dsimp only [D, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg hD (Real.exp_nonneg _)
  refine ⟨B, hB, ?_⟩
  intro z
  have hzbound :=
    coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
      p hM hT heta heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed hsmall
        hdata_full hdata_energy z
  refine ⟨hzbound.1, hzbound.2.trans ?_⟩
  have hexp : Real.exp (lambda * z.1) ≤ Real.exp (lambda * T) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left z.2.2 hlambda.le
  have hDz : D * Real.exp (lambda * z.1) ≤ B := by
    dsimp only [B]
    exact mul_le_mul_of_nonneg_left hexp hD
  simpa only [D] using (sq_le_sq₀
    (mul_nonneg hD (Real.exp_nonneg _)) hB).2 hDz
end Chemotaxis.Paper1
end
end

section
open Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Full exponential H0 control dominates the value energy at every fixed
logistic cap, with the same bound. -/
theorem capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
    {eta R F : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2 := by
  have hcap : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2) :=
    capWeight_mul_sq_integrable_of_full hw hfull
  refine ⟨hcap, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤
        ∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2 := by
      apply integral_mono hcap hfull
      intro x
      exact mul_le_mul_of_nonneg_right
        (capWeight_le_full eta R x) (sq_nonneg _)
    _ ≤ F ^ 2 := hfull_energy
/-- Full exponential H0 control produces the crude fixed-step raw-DQ cap
bound.  The displayed constant depends on the step but not on the cap
radius. -/
theorem capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2 := by
  have hvalue :=
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy
  obtain ⟨Z, hZrep, hZnorm⟩ :=
    exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
      heta hh hF hw hvalue.1 hvalue.2
  have hK : 0 ≤ eta * F +
      Real.sqrt
        (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F :=
    add_nonneg (mul_nonneg heta hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hcap := capEnergy_of_wholeLineRealL2_rep hK Z
    (by simpa only [rawSpatialDifferenceQuotient] using hZrep) hZnorm
  exact hcap
/-- Bundled fixed-cap value/raw-DQ inputs obtained from one exact-weight H0
bound. -/
theorem capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
    (Integrable (fun x : ℝ => capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) := by
  exact ⟨
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy,
    capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
      (R := R) heta hh hF hw hfull hfull_energy⟩
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform cap-`L²` representatives for a sequence of raw quotients pass to
the continuous pointwise limit with the same norm bound. -/
theorem exists_capWeighted_rawDQLimitL2_of_uniform_representatives
    {eta R B : ℝ} {w q : ℝ → ℝ} {step : ℕ → ℝ}
    (hB : 0 ≤ B) (hw : Continuous w) (hq : Continuous q)
    (hconv : ∀ x, Tendsto
      (fun n => rawSpatialDifferenceQuotient eta (step n) w x)
      atTop (𝓝 (q x)))
    (hrep : ∀ n, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        rawSpatialDifferenceQuotient eta (step n) w x) ∧
      ‖Z‖ ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x * q x) ∧
      ‖Z‖ ≤ B := by
  let G : ℕ → ℝ → ℝ := fun n x => capWeightSqrt eta R x *
    rawSpatialDifferenceQuotient eta (step n) w x
  let f : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  have hraw_cont : ∀ n,
      Continuous (rawSpatialDifferenceQuotient eta (step n) w) := by
    intro n
    unfold rawSpatialDifferenceQuotient spatialDifferenceQuotient
    fun_prop
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeightSqrt_continuous eta R).mul
      (hraw_cont n)).aestronglyMeasurable
  have hG_sq : ∀ n, Integrable (fun x : ℝ => G n x ^ 2) volume := by
    intro n
    obtain ⟨Z, hZrep, _hZnorm⟩ := hrep n
    have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
    refine hZsq.congr ?_
    filter_upwards [hZrep] with x hx
    rw [hx]
  have hG_bound : ∀ n, (∫ x : ℝ, G n x ^ 2) ≤ B ^ 2 := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hrep n
    have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
      Z Z hZrep hZrep
    rw [real_inner_self_eq_norm_sq] at hinner
    have hEq : (∫ x : ℝ, G n x ^ 2) = ‖Z‖ ^ 2 := by
      simpa only [G, pow_two] using hinner
    rw [hEq]
    exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
  have hGconv : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    intro x
    exact tendsto_const_nhds.mul (hconv x)
  have hfatou := integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    hG_meas hG_sq hG_bound hGconv
  have hf_meas : AEStronglyMeasurable f volume :=
    ((capWeightSqrt_continuous eta R).mul hq).aestronglyMeasurable
  let Z := wholeLineRealL2OfSqIntegrable f hf_meas hfatou.1
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae
    f hf_meas hfatou.1, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq f hf_meas hfatou.1
  have hsq : ‖Z‖ ^ 2 ≤ B ^ 2 := hnormsq.le.trans hfatou.2
  dsimp only [f] at *
  exact (sq_le_sq₀ (norm_nonneg Z) hB).mp hsq
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform fixed-cap raw-difference-quotient estimates pass to the actual
raw derivative bracket. -/
theorem exists_capWeighted_rawPopulationXL2_of_uniform_rawDQ
    {eta R B c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hB : 0 ≤ B)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hU1 : ContDiff ℝ 1 U)
    (hrep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          rawSpatialDifferenceQuotient eta
            ((1 : ℝ) / (n + 1))
            (fun y => coMovingPath c u t y - U y) x) ∧
      ‖Z‖ ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          rawPopulationX eta (coMovingPath c u) U t x) ∧
      ‖Z‖ ≤ B := by
  have hw : Continuous (fun y => coMovingPath c u t y - U y) :=
    hu1.continuous.sub hU1.continuous
  have hdu : Continuous (deriv (coMovingPath c u t)) :=
    hu1.continuous_deriv (by norm_num)
  have hdU : Continuous (deriv U) :=
    hU1.continuous_deriv (by norm_num)
  have hraw : Continuous
      (rawPopulationX eta (coMovingPath c u) U t) := by
    unfold rawPopulationX
    exact (continuous_const.mul (hu1.continuous.sub hU1.continuous)).add
      (hdu.sub hdU)
  have hstep : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop
      (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))
    · filter_upwards with n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact one_div_ne_zero (ne_of_gt hn)
  refine exists_capWeighted_rawDQLimitL2_of_uniform_representatives
    (eta := eta) (R := R) (B := B)
    (w := fun y => coMovingPath c u t y - U y)
    (q := rawPopulationX eta (coMovingPath c u) U t)
    (step := fun n : ℕ => (1 : ℝ) / (n + 1))
    hB hw hraw ?_ hrep
  intro x
  have hderiv :=
    ((hu1.differentiable (by norm_num) x).hasDerivAt.sub
      (hU1.differentiable (by norm_num) x).hasDerivAt)
  have hlim := rawSpatialDifferenceQuotient_tendsto
    (eta := eta) hderiv
  exact hlim.comp hstep
/-- A single bound uniform in both the cap radius and the canonical nonzero
finite-difference steps yields the exact weighted `hWx2` integrability input.
-/
theorem weightedPopulationX_sq_integrable_of_uniform_rawDQ
    {eta B c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta) (hB : 0 ≤ B)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hU1 : ContDiff ℝ 1 U)
    (hrep : ∀ N n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (N : ℝ) x *
          rawSpatialDifferenceQuotient eta
            ((1 : ℝ) / (n + 1))
            (fun y => coMovingPath c u t y - U y) x) ∧
      ‖Z‖ ≤ B) :
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2)
      volume := by
  have hdu : Continuous (deriv (coMovingPath c u t)) :=
    hu1.continuous_deriv (by norm_num)
  have hdU : Continuous (deriv U) :=
    hU1.continuous_deriv (by norm_num)
  refine weightedPopulationX_sq_integrable_of_uniform_cap_representatives
    heta hB ?_ ?_
  · unfold rawPopulationX
    exact (continuous_const.mul (hu1.continuous.sub hU1.continuous)).add
      (hdu.sub hdU)
  · intro N
    exact exists_capWeighted_rawPopulationXL2_of_uniform_rawDQ
      hB hu1 hU1 (hrep N)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The exact-weight initial distance to a traveling wave supplies all four
fixed-cap inputs consumed by the concrete raw-DQ PDE step.  The raw-DQ radius
is exposed explicitly so that its `|h⁻¹|` loss can be used by the subsequent
Henry-profile closure. -/
theorem exists_uniform_capWeighted_mildFixedPoint_wave_value_rawDQ_hypotheses_finiteHorizon
    (p : CMParams)
    {M T eta c h B₀ D E Kflux FD B : ℝ}
    (hT : 0 ≤ T) (heta : 0 < eta) (heta_one : eta < 1)
    (hh : h ≠ 0) (hB₀ : 0 ≤ B₀)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 t)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2) ≤ B₀ ^ 2) :
    ∃ F X : ℝ, 0 ≤ F ∧ 0 ≤ X ∧
      X = eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F ∧
      ∀ R : ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (fun x : ℝ =>
          capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (fun x : ℝ =>
          capWeight eta R x *
            |eta * ((wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x) +
              spatialDifferenceQuotient h (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p
                    (zero_le_one.trans
                      ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                    hT u₀ hsmall) s).1 (y + c * s) - Uw y) x| ^ 2)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T,
          (∫ x : ℝ, capWeight eta R x *
            |eta * ((wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x) +
              spatialDifferenceQuotient h (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p
                    (zero_le_one.trans
                      ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                    hT u₀ hsmall) s).1 (y + c * s) - Uw y) x| ^ 2) ≤
            X ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T,
          (∫ x : ℝ, capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p
                  (zero_le_one.trans
                    ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                  hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ≤
            F ^ 2) := by
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChi
  have hM : 0 ≤ M := zero_le_one.trans hM1
  let hUunif : UniformContinuous Uw :=
    travelingWave_U_uniformContinuous hTW hreg.U_cont
  let hUM : ∀ x, |Uw x| ≤ M := fun x => by
    rw [abs_of_pos (hTW.U_pos x)]
    exact (hbound.le_MChi x).trans hMChi
  let uW : WholeLineBUC :=
    wholeLineTranslatedProfileBUC Uw hUunif M hUM c 0
  let W : WholeLineBUCTrajectory T :=
    wholeLineTranslatedProfileTrajectoryFrom hT Uw hUunif M hUM c 0
  have hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT uW) W := by
    simpa only [hUunif, hUM, uW, W] using
      (IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
        p hTW hbound hreg hT hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int (a := 0))
  have hdata_full' : Integrable (fun y : ℝ =>
      Real.exp (2 * eta * y) * |u₀.1 y - uW.1 y| ^ 2) := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_full
  have hdata_energy' : (∫ y : ℝ,
      Real.exp (2 * eta * y) * |u₀.1 y - uW.1 y| ^ 2) ≤ B₀ ^ 2 := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_energy
  obtain ⟨F, hF, hH₀⟩ :=
    exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
      p hM hT heta heta_one hB₀ u₀ uW W hfixed hsmall
        hdata_full' hdata_energy'
  let X : ℝ := eta * F +
    Real.sqrt
      (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact add_nonneg (mul_nonneg heta.le hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  refine ⟨F, X, hF, hX, rfl, ?_⟩
  intro R
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  have hinputs : ∀ s ∈ Set.Icc (0 : ℝ) T,
      let w : ℝ → ℝ := fun x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
      (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
        (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
      (Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤ X ^ 2) := by
    intro s hs
    let z : Set.Icc (0 : ℝ) T := ⟨s, hs⟩
    let w : ℝ → ℝ := fun x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj z :=
      wholeLineBUCTrajectoryExtend_eq hT Traj hs
    have hWshift : ∀ x : ℝ, (W z).1 (x + c * s) = Uw x := by
      intro x
      dsimp only [W, wholeLineTranslatedProfileTrajectoryFrom_apply]
      congr 1
      ring
    have hw : Continuous w := by
      exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
        (continuous_id.add continuous_const)).sub hreg.U_cont
    have hfun : (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w x| ^ 2) =
        fun x : ℝ => Real.exp (2 * eta * x) *
          |(Traj z).1 (x + c * z.1) - (W z).1 (x + c * z.1)| ^ 2 := by
      funext x
      dsimp only [w, z]
      rw [hext, hWshift]
    have hfull : Integrable (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w x| ^ 2) := by
      rw [hfun]
      exact (hH₀ z).1
    have hfull_energy : (∫ x : ℝ,
        Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2 := by
      rw [hfun]
      exact (hH₀ z).2
    have hcap := capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta.le hh hF hw hfull hfull_energy
    refine ⟨hcap.1, hcap.2.1, ?_⟩
    dsimp only [X]
    exact hcap.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (hinputs s hs).1.1
  · intro s hs
    simpa only [rawSpatialDifferenceQuotient] using (hinputs s hs).2.1
  · intro s hs
    simpa only [rawSpatialDifferenceQuotient] using (hinputs s hs).2.2
  · intro s hs
    exact (hinputs s hs).1.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The traveling-wave `H0` producer can be normalized so that its exact
exponential-weight radius is chosen before any spatial-difference step. -/
theorem exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
    (p : CMParams)
    {M T eta c B₀ D E Kflux FD B : ℝ}
    (hT : 0 ≤ T) (heta : 0 < eta) (heta_one : eta < 1)
    (hB₀ : 0 ≤ B₀)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 t)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2) ≤ B₀ ^ 2) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p
                (zero_le_one.trans
                  ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ∧
        (∫ x : ℝ, Real.exp (2 * eta * x) *
          |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p
                (zero_le_one.trans
                  ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
                hT u₀ hsmall) s).1 (x + c * s) - Uw x| ^ 2) ≤ F ^ 2 := by
  have hM : 0 ≤ M :=
    zero_le_one.trans ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi)
  obtain ⟨F, X, hF, _hX, _hXeq, hcap⟩ :=
    exists_uniform_capWeighted_mildFixedPoint_wave_value_rawDQ_hypotheses_finiteHorizon
      p hT heta heta_one (by norm_num : (1 : ℝ) ≠ 0) hB₀ u₀ hsmall
        hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata_full hdata_energy
  refine ⟨F, hF, ?_⟩
  intro s hs
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let w : ℝ → ℝ := fun x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - Uw x
  have hw : Continuous w := by
    exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
      (continuous_id.add continuous_const)).sub hreg.U_cont
  have hcap_int : ∀ n : ℕ,
      Integrable (fun x : ℝ => capWeight eta (n : ℝ) x * |w x| ^ 2) := by
    intro n
    simpa only [w, Traj] using (hcap (n : ℝ)).1 s hs
  have hcap_bound : ∀ n : ℕ,
      (∫ x : ℝ, capWeight eta (n : ℝ) x * |w x| ^ 2) ≤ F ^ 2 := by
    intro n
    simpa only [w, Traj] using (hcap (n : ℝ)).2.2.2 s hs
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := F ^ 2) heta hw hcap_int hcap_bound
  refine ⟨?_, ?_⟩
  · simpa only [w, Traj] using hfull
  · have hlimit := tentEnergy_mono_limit heta hw hfull
    have hle := le_of_tendsto hlimit (Eventually.of_forall hcap_bound)
    simpa only [w, Traj] using hle
/-- Natural local fixed-point producer for the exact weighted spatial
gradient at every positive time of the contraction horizon.  The only
weighted datum is exact-weight `L²` integrability at the initial face; its
numeric radius is selected internally. -/
theorem weightedPopulationX_sq_integrable_mildFixedPoint_wave_positive
    (p : CMParams)
    {M T Blog eta c t D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 < t) (htT : t ≤ T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) Uw t x ^ 2)
      volume := by
  dsimp only
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let E₀ : ℝ := ∫ y : ℝ,
    Real.exp (2 * eta * y) * |u₀.1 y - Uw y| ^ 2
  let B₀ : ℝ := Real.sqrt E₀
  have hE₀ : 0 ≤ E₀ := by
    dsimp only [E₀]
    exact integral_nonneg fun y =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have hdata_energy :
      (∫ y : ℝ, Real.exp (2 * eta * y) * |u₀.1 y - Uw y| ^ 2) ≤
        B₀ ^ 2 := by
    dsimp only [B₀, E₀]
    rw [Real.sq_sqrt hE₀]
  obtain ⟨F, hF, hfullAuto⟩ :=
    exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
      p hT heta heta_one hB₀ u₀ hsmall hTW hbound hreg hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int hdata_full hdata_energy
  have hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          Uw x| ^ 2) ≤ F ^ 2 := by
    intro s hs
    simpa only [Traj] using hfullAuto s hs
  obtain ⟨C, hC, hrepRaw⟩ :=
    exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave
      p hM hT ht htT hBlog heta heta_one hF u₀ hsmall hstrip
        hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int hfull
  have hrep : ∀ N n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (N : ℝ) x *
          rawSpatialDifferenceQuotient eta ((1 : ℝ) / (n + 1))
            (fun y => coMovingPath c u t y - Uw y) x) ∧
      ‖Z‖ ≤ C := by
    intro N n
    simpa only [u, Traj, coMovingPath] using hrepRaw N n
  let z : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT⟩
  have hwindow : ∀ s ∈ Set.Icc (t / 2) t, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x ∈
        Set.Icc (0 : ℝ) M := by
    intro s hs x
    have hsT : s ∈ Set.Icc (0 : ℝ) T := by
      constructor
      · have htHalf : 0 < t / 2 := by linarith
        exact htHalf.le.trans hs.1
      · exact hs.2.trans htT
    rw [wholeLineBUCTrajectoryExtend_eq hT Traj hsT]
    exact hstrip ⟨s, hsT⟩ x
  have hslice2 : ContDiff ℝ 2 (fun x => (Traj z).1 x) := by
    exact wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive
      (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ)) p hM hT u₀ hsmall
        z ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hwindow
  have hext : wholeLineBUCTrajectoryExtend hT Traj t = Traj z :=
    wholeLineBUCTrajectoryExtend_eq hT Traj ⟨ht.le, htT⟩
  have hslice2ext : ContDiff ℝ 2
      (fun x => (wholeLineBUCTrajectoryExtend hT Traj t).1 x) := by
    rw [hext]
    exact hslice2
  have hu1 : ContDiff ℝ 1 (coMovingPath c u t) := by
    have hshift2 : ContDiff ℝ 2 (coMovingPath c u t) := by
      exact ContDiff.two_shift hslice2ext (c * t)
    exact hshift2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 Uw := by
    exact contDiff_one_iff_deriv.2
      ⟨fun x => hreg.U_diff x, hreg.deriv_U_cont⟩
  exact weightedPopulationX_sq_integrable_of_uniform_rawDQ
    heta hC hu1 hU1 hrep
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Constant time extension commutes with a fixed spatial translation. -/
theorem wholeLineBUCTrajectoryExtend_spatialTranslate
    {T s d : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T) :
    wholeLineBUCTrajectoryExtend hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d (wholeLineBUCTrajectoryExtend hT U s) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rfl
/-- The totalized modified heat flow commutes with spatial translation. -/
theorem wholeLineCauchyHeatBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatBUCTotal, dif_pos ht,
      wholeLineCauchyHeatBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatBUCTotal, ht]
/-- The totalized modified heat-gradient flow commutes with spatial
translation. -/
theorem wholeLineCauchyHeatGradientBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatGradientBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatGradientBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatGradientBUCTotal, dif_pos ht,
      wholeLineCauchyHeatGradientBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatGradientBUCTotal, ht,
      wholeLineBUCTranslate_apply]
/-- The truncated chemotactic flux commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedFluxBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedFluxBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedFluxBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedFluxBUC_apply,
    wholeLineBUCTranslate_apply]
  exact (wholeLineCauchyTruncatedFlux_comp_add_const p hM
            (WholeLineBUC.isCUnifBdd u) d x).symm
/-- The truncated shifted reaction commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedReactionBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedReactionBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedReactionBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedReactionBUC_apply,
    wholeLineBUCTranslate_apply]
  rfl
/-- The compact-trajectory flux source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyFluxSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyFluxSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyFluxSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedFluxBUC_spatialTranslate p hM _
/-- The compact-trajectory reaction source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyReactionSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyReactionSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyReactionSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedReactionBUC_spatialTranslate p hM _
/-- The gradient Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyGradientBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyGradientBUCIntegrand
  rw [wholeLineCauchyFluxSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatGradientBUCTotal_spatialTranslate _ _ _
/-- The value Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyValueBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyValueBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyValueBUCIntegrand
  rw [wholeLineCauchyReactionSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatBUCTotal_spatialTranslate _ _ _
/-- A fixed BUC translation commutes with Bochner interval integration. -/
theorem wholeLineBUCTranslate_intervalIntegral
    {a b d : ℝ} {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) :
    wholeLineBUCTranslate d (∫ s in a..b, F s) =
      ∫ s in a..b, wholeLineBUCTranslate d (F s) := by
  have hcomm :
      (∫ s in a..b, wholeLineBUCTranslateCLM d (F s)) =
        wholeLineBUCTranslateCLM d (∫ s in a..b, F s) :=
    @ContinuousLinearMap.intervalIntegral_comp_comm
      ℝ WholeLineBUC WholeLineBUC
      WholeLineBUC.normedAddCommGroup inferInstance
      a b volume F
      inferInstance inferInstance WholeLineBUC.normedAddCommGroup
      inferInstance inferInstance
      wholeLineBUCMetricCompleteSpace wholeLineBUCMetricCompleteSpace
      (wholeLineBUCTranslateCLM d) hF
  simpa only [wholeLineBUCTranslateCLM_apply] using hcomm.symm
/-- The gradient Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyGradientDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyGradientDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    p hM hT U
/-- The value Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyValueDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyValueDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyValueDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyValueBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyValueBUCIntegrand_spatialTranslate
    p hM hT U
/-- The full truncated BUC mild map is covariant under a fixed spatial
translation of both datum and trajectory. -/
theorem wholeLineCauchyBUCMildMap_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)
        (wholeLineBUCTrajectorySpatialTranslate hT d U) =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildMap p hM hT u₀ U) := by
  apply ContinuousMap.ext
  intro z
  simp only [wholeLineCauchyBUCMildMap_apply]
  rw [wholeLineCauchyHeatBUCTotal_spatialTranslate]
  rw [wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  rw [wholeLineCauchyValueDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  change
    wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal z.1 u₀) +
          (-p.χ) • wholeLineBUCTranslate d
            (wholeLineCauchyGradientDuhamelBUC p hM hT U z.1) +
        wholeLineBUCTranslate d
          (wholeLineCauchyValueDuhamelBUC p hM hT U z.1) =
      wholeLineBUCTranslate d
        (wholeLineCauchyHeatBUCTotal z.1 u₀ +
            (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U z.1 +
          wholeLineCauchyValueDuhamelBUC p hM hT U z.1)
  rw [wholeLineBUCTranslate_add, wholeLineBUCTranslate_add,
    wholeLineBUCTranslate_smul]
/-- Spatial covariance of the canonical Banach fixed point. -/
theorem wholeLineCauchyBUCMildFixedPoint_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    wholeLineCauchyBUCMildFixedPoint p hM hT
        (wholeLineBUCTranslate d u₀) hsmall =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) := by
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let V := wholeLineBUCTrajectorySpatialTranslate hT d U
  have hVfix : IsFixedPt
      (wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)) V := by
    change wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V = V
    rw [show wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V =
          wholeLineBUCTrajectorySpatialTranslate hT d
            (wholeLineCauchyBUCMildMap p hM hT u₀ U) by
      simpa only [U, V] using
        wholeLineCauchyBUCMildMap_spatialTranslate p hM hT u₀ U]
    rw [show wholeLineCauchyBUCMildMap p hM hT u₀ U = U by
      exact wholeLineCauchyBUCMildFixedPoint_isFixedPt
        p hM hT u₀ hsmall]
  have hcanon := wholeLineCauchyBUCMildFixedPoint_isFixedPt
    p hM hT (wholeLineBUCTranslate d u₀) hsmall
  exact (wholeLineCauchyBUCMildMap_contracting p hM hT
    (wholeLineBUCTranslate d u₀) hsmall).fixedPoint_unique'
      hcanon hVfix
/-- The preferred translated segment is exactly the spatial translate of the
untranslated preferred segment. -/
theorem wholeLineCauchyGlobalPreferredTranslatedSegment_eq
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) :
    wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t =
      wholeLineBUCTrajectorySpatialTranslate
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t)
        (wholeLineCauchyGlobalSegment p u₀
          (wholeLineCauchyGlobalIndex p u₀ t)) := by
  simpa only [wholeLineCauchyGlobalPreferredTranslatedSegment,
    wholeLineCauchyGlobalPreferredTranslatedDatum,
    wholeLineCauchyGlobalSegment] using
    wholeLineCauchyBUCMildFixedPoint_spatialTranslate p
      (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalDatum p u₀
        (wholeLineCauchyGlobalIndex p u₀ t))
      (wholeLineCauchyGlobalSegmentTime_rate p u₀)
/-- At a positive global time, the global moving-frame slice equals the
moving-frame slice of the phase-normalized preferred translated segment at
its local time. -/
theorem wholeLineCauchyGlobal_coMoving_eq_preferredTranslatedSegment
    (p : CMParams) (u₀ : WholeLineBUC) {c t : ℝ} (ht : 0 < t) :
    coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      coMovingPath c
        (fun s x =>
          (wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) s).1 x)
        (wholeLineCauchyGlobalLocalTime p u₀ t) := by
  funext x
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  have hq : q ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨(wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le⟩
  have hext := wholeLineBUCTrajectoryExtend_eq
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
    (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) hq
  have hglobal := congrFun
    (wholeLineCauchyGlobal_coMoving_eq_fixedPointCoMoving_localTime
      p u₀ (c := c) ht) x
  have hglobal' : wholeLineCauchyGlobalU p u₀ t (x + c * t) =
      (wholeLineCauchyGlobalSegment p u₀
        (wholeLineCauchyGlobalIndex p u₀ t) ⟨q, hq⟩).1
        (x + d + c * q) := by
    calc
      wholeLineCauchyGlobalU p u₀ t (x + c * t) =
          wholeLineCauchyBUCMildFixedPointCoMovingPath p
            (wholeLineCauchyGlobalClamp_pos p u₀).le
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalDatum p u₀
              (wholeLineCauchyGlobalIndex p u₀ t))
            (wholeLineCauchyGlobalSegmentTime_rate p u₀) c q (x + d) := by
        exact hglobal
      _ = (wholeLineCauchyGlobalSegment p u₀
            (wholeLineCauchyGlobalIndex p u₀ t) ⟨q, hq⟩).1
            (x + d + c * q) := by
        rw [wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem
          p (wholeLineCauchyGlobalClamp_pos p u₀).le
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalDatum p u₀
              (wholeLineCauchyGlobalIndex p u₀ t))
            (wholeLineCauchyGlobalSegmentTime_rate p u₀) c q (x + d) hq]
        rfl
  unfold coMovingPath at hglobal ⊢
  change wholeLineCauchyGlobalU p u₀ t (x + c * t) =
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t) q).1
        (x + c * q)
  rw [hext]
  rw [wholeLineCauchyGlobalPreferredTranslatedSegment_eq]
  simp only [wholeLineBUCTrajectorySpatialTranslate_apply]
  rw [hglobal']
  congr 1
  dsimp only [d]
  ring
/-- At an arbitrary positive global time, the local raw-DQ/Henry producer
applies to the phase-normalized preferred segment.  The sole global weighted
input is exact-weight `H0` integrability of that segment's translated restart
datum. -/
theorem weightedPopulationX_sq_integrable_global_positive
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hBlog : 0 ≤ Blog)
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |(wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t).1 y -
        Uw y| ^ 2)) :
    Integrable (fun x =>
      weightedPopulationX eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) Uw t x ^ 2)
      volume := by
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
  have hq : 0 < q := by
    simpa only [q] using wholeLineCauchyGlobalLocalTime_pos p u₀ ht
  have hqH : q ≤ H := by
    exact (show q < H from by
      simpa only [q, H] using
        wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le
  have hstrip : ∀ z : Set.Icc (0 : ℝ) H, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) z).1 x ∈
          Set.Icc (0 : ℝ) (wholeLineCauchyGlobalClamp p u₀) := by
    intro z x
    have hbase :=
      (wholeLineCauchyGlobalDatum_segment_bounds
        p hregime u₀ hu₀ n).2.1 z (x + d)
    change
      (wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t z).1 x ∈
        Set.Icc (0 : ℝ) (wholeLineCauchyGlobalClamp p u₀)
    rw [wholeLineCauchyGlobalPreferredTranslatedSegment_eq]
    simpa only [wholeLineBUCTrajectorySpatialTranslate_apply, n, d, H]
      using hbase
  have hlocal : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) Uw q x ^ 2)
      volume := by
    exact (weightedPopulationX_sq_integrable_mildFixedPoint_wave_positive
              p
              (M := wholeLineCauchyGlobalClamp p u₀)
              (T := wholeLineCauchyGlobalSegmentTime p u₀)
              (Blog := Blog) (eta := eta) (c := c)
              (t := wholeLineCauchyGlobalLocalTime p u₀ t)
              (D := D) (E := E) (Kflux := Kflux) (FD := FD) (B := B)
              (wholeLineCauchyGlobalClamp_pos p u₀).le
              (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
              hq hqH hBlog heta heta_one
              (wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t)
              (wholeLineCauchyGlobalSegmentTime_rate p u₀)
              hstrip hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont
              hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
              hdata_full)
  have hco : coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      coMovingPath c u q := by
    simpa only [u, Traj, q] using
      wholeLineCauchyGlobal_coMoving_eq_preferredTranslatedSegment
        p u₀ (c := c) ht
  have hfield : (fun x =>
      weightedPopulationX eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) Uw t x ^ 2) =
      fun x => weightedPopulationX eta (coMovingPath c u) Uw q x ^ 2 := by
    funext x
    unfold weightedPopulationX weightedPopulation
    rw [hco]
  rw [hfield]
  exact hlocal
/-- Nonpositive sensitivity supplies both the canonical ceiling regime and
the `MChi`-inside-clamp condition automatically.  Thus, in the Paper 1
stability branch, the only global weighted premise left by the preferred
restart construction is the exact-weight `H0` datum at that restart. -/
theorem weightedPopulationX_sq_integrable_global_chi_nonpos
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hBlog : 0 ≤ Blog)
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |(wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t).1 y -
        Uw y| ^ 2)) :
    Integrable (fun x =>
      weightedPopulationX eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) Uw t x ^ 2)
      volume := by
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi
  have hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀ := by
    rw [MChi_eq_one_of_chi_nonpos p hchi]
    have hstable : 1 ≤ wholeLineCauchyStableCeiling p u₀ :=
      wholeLineCauchyStableCeiling_one_le hregime u₀
    unfold wholeLineCauchyGlobalClamp
    linarith
  exact weightedPopulationX_sq_integrable_global_positive
    p hregime u₀ hu₀ ht hBlog heta heta_one hTW hbound hreg hMChi hlog
      hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
      hreact hreact_cont hgrad_int hdata_full
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The population component of a regular traveling wave is `C²`; the
wave equation realizes its second derivative as a continuous lower-order
expression. -/
theorem TravelingWaveRegularity.U_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 U := by
  have hUdiff : Differentiable ℝ U := hreg.U_diff
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hVxcont : Continuous (deriv V) := hVderivDiff.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hTW.U_pos x).le
  have hsecondEq : deriv (deriv U) = fun x =>
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    funext x
    have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
      (hreg.V_deriv_diff x) (hU0 x)
      (by have := hTW.ode_V x; linarith)
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_U x
    rw [hchem, hiD2] at hode
    linarith
  have hpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m - 1))
  have hpowm : Continuous (fun x => (U x) ^ p.m) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m))
  have hpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ))
  have hpowalpha : Continuous (fun x => (U x) ^ p.α) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hα] : 0 ≤ p.α))
  have hsecondCont : Continuous (deriv (deriv U)) := by
    rw [hsecondEq]
    have hchemCoeff : Continuous (fun x =>
        p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      (((continuous_const.mul continuous_const).mul hpowm1).mul hVxcont)
    have hdrift : Continuous (fun x =>
        c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      continuous_const.sub hchemCoeff
    have hfirst : Continuous (fun x =>
        -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
          deriv U x) :=
      hdrift.neg.mul hreg.deriv_U_cont
    have hsignal : Continuous (fun x => V x - (U x) ^ p.γ) :=
      hVdiff.continuous.sub hpowgamma
    have hchem : Continuous (fun x =>
        p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (continuous_const.mul hpowm).mul hsignal
    have honeMinus : Continuous (fun x => 1 - (U x) ^ p.α) :=
      continuous_const.sub hpowalpha
    have hreaction : Continuous (fun x => U x * (1 - (U x) ^ p.α)) :=
      hreg.U_cont.mul honeMinus
    exact hfirst.add (hchem.sub hreaction)
  have hderivC1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hreg.deriv_U_diff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hUdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineCauchyGlobalTranslatedDatumIndex_zero
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) :
    wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c 0 = u₀ := by
  ext x
  simp [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineCauchyGlobalDatum]
/-- The translated successor datum is the preceding translated canonical
segment at the half-step, observed in the moving coordinate. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_succ_apply
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) (n : ℕ) (x : ℝ) :
    (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c (n + 1)).1 x =
      (wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        ⟨wholeLineCauchyGlobalStep p u₀,
          (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩).1
        (x + c * wholeLineCauchyGlobalStep p u₀) := by
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let delta := wholeLineCauchyGlobalStep p u₀
  let zdelta : Set.Icc (0 : ℝ) H :=
    ⟨delta, (wholeLineCauchyGlobalStep_pos p u₀).le,
      by
        dsimp only [H, delta]
        rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
        linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩
  simp only [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineCauchyGlobalDatum, wholeLineBUCTranslate_apply,
    Nat.cast_add, Nat.cast_one]
  rw [wholeLineCauchyBUCMildFixedPoint_spatialTranslate]
  simp only [wholeLineBUCTrajectorySpatialTranslate_apply]
  congr 1
  ring
/-- Integrability of the exact-weight initial perturbation is sufficient for
finite-horizon H0 propagation; the scalar initial radius is constructed from
the integral itself. -/
theorem coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_finiteHorizon
    (p : CMParams) {M T eta c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2)) :
    ∀ z : Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) := by
  let I : ℝ := ∫ y : ℝ, Real.exp (2 * eta * y) *
    |u₀₂.1 y - u₀₁.1 y| ^ 2
  let B₀ : ℝ := Real.sqrt I
  have hI : 0 ≤ I := by
    dsimp only [I]
    exact integral_nonneg fun y =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have henergy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2 := by
    change I ≤ (Real.sqrt I) ^ 2
    rw [sq_sqrt hI]
  obtain ⟨B, hB, hprop⟩ :=
    exists_bound_coMoving_mildFixedPoint_difference_fullWeightedL2_finiteHorizon
      p hM hT heta heta_one hB₀ u₀₂ u₀₁ W hfixed hsmall
        hdata_full henergy
  exact fun z => (hprop z).1
/-- Exact-weight H0 propagation along every canonical half-step, relative to
any phase-normalized fixed reference trajectory. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable
    (p : CMParams) (u₀ : WholeLineBUC) {eta c : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    (uWave : WholeLineBUC)
    (W : WholeLineBUCTrajectory (wholeLineCauchyGlobalSegmentTime p u₀))
    (hfixed : IsFixedPt
      (wholeLineCauchyBUCMildMap p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le uWave) W)
    {Uw : ℝ → ℝ}
    (huWave : ∀ x, uWave.1 x = Uw x)
    (hW : ∀ z x, (W z).1 (x + c * z.1) = Uw x)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    ∀ n : ℕ, Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
        Uw x| ^ 2) := by
  intro n
  induction n with
  | zero =>
      simpa only [wholeLineCauchyGlobalTranslatedDatumIndex_zero] using hinitial
  | succ n ih =>
      let H := wholeLineCauchyGlobalSegmentTime p u₀
      let delta := wholeLineCauchyGlobalStep p u₀
      let zdelta : Set.Icc (0 : ℝ) H :=
        ⟨delta, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp only [H, delta]
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith [wholeLineCauchyGlobalStep_pos p u₀]⟩
      have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
          |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
            uWave.1 x| ^ 2) := by
        refine ih.congr (ae_of_all _ fun x => ?_)
        simp only [huWave x]
      have hnext :=
        coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_finiteHorizon
          p (c := c) (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          heta heta_one
          (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n) uWave W
          hfixed (wholeLineCauchyGlobalSegmentTime_rate p u₀) hdata zdelta
      refine hnext.congr (ae_of_all _ fun x => ?_)
      dsimp only [zdelta, delta, H]
      rw [wholeLineCauchyGlobalTranslatedDatumIndex_succ_apply]
      rw [hW]
/-- Traveling-wave specialization of the canonical restart induction.  All
analytic assumptions below are unweighted stationary-wave facts used only to
realize the reference as a fixed point of the same clamped mild map. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable_wave
    (p : CMParams) (u₀ : WholeLineBUC) {eta c D E Kflux FD B : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    ∀ n : ℕ, Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
        Uw x| ^ 2) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChi
  have hM : 0 ≤ M := zero_le_one.trans hM1
  let hUunif : UniformContinuous Uw :=
    travelingWave_U_uniformContinuous hTW hreg.U_cont
  let hUM : ∀ x, |Uw x| ≤ M := fun x => by
    rw [abs_of_pos (hTW.U_pos x)]
    exact (hbound.le_MChi x).trans hMChi
  let uWave : WholeLineBUC :=
    wholeLineTranslatedProfileBUC Uw hUunif M hUM c 0
  let W : WholeLineBUCTrajectory H :=
    wholeLineTranslatedProfileTrajectoryFrom
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      Uw hUunif M hUM c 0
  have hfixed : IsFixedPt
      (wholeLineCauchyBUCMildMap p hM
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le uWave) W := by
    simpa only [M, H, hUunif, hUM, uWave, W] using
      (IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
        p hTW hbound hreg
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int (a := 0))
  have huWave : ∀ x, uWave.1 x = Uw x := by
    intro x
    simp only [uWave, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
  have hW : ∀ z x, (W z).1 (x + c * z.1) = Uw x := by
    intro z x
    simp only [W, wholeLineTranslatedProfileTrajectoryFrom_apply,
      zero_add]
    congr 1
    ring
  exact wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable
    p u₀ heta heta_one uWave W hfixed huWave hW hinitial
/-- The preferred translated datum used by the positive-time global chart is
exactly the indexed phase-normalized datum, so the preceding induction closes
the former global `hWx2` H0 leaf. -/
theorem wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
    (p : CMParams) (u₀ : WholeLineBUC) {eta c t D E Kflux FD B : ℝ}
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hinitial : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |u₀.1 x - Uw x| ^ 2)) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |(wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t).1 x -
        Uw x| ^ 2) := by
  simpa only [wholeLineCauchyGlobalPreferredTranslatedDatum,
    wholeLineCauchyGlobalPreferredSpatialShift,
    wholeLineCauchyGlobalTranslatedDatumIndex] using
    (wholeLineCauchyGlobalTranslatedDatumIndex_fullWeightedL2_integrable_wave
      p u₀ heta heta_one hTW hbound hreg hMChi hD hFD hB
      hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
      hreact_cont hgrad_int hinitial (wholeLineCauchyGlobalIndex p u₀ t))
/-- Natural χ≤0 global weighted-gradient producer.  The original weighted
initial closeness is propagated internally to the preferred restart datum;
no positive-time weighted H0 hypothesis remains. -/
theorem weightedPopulationX_sq_integrable_global_chi_nonpos_of_initialCloseness
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hBlog : 0 ≤ Blog)
    (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hclose : WeightedL2InitialCloseness eta u₀.1 Uw) :
    Integrable (fun x =>
      weightedPopulationX eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) Uw t x ^ 2)
      volume := by
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi
  have hMChi : MChi p ≤ wholeLineCauchyGlobalClamp p u₀ := by
    rw [MChi_eq_one_of_chi_nonpos p hchi]
    have hstable : 1 ≤ wholeLineCauchyStableCeiling p u₀ :=
      wholeLineCauchyStableCeiling_one_le hregime u₀
    unfold wholeLineCauchyGlobalClamp
    linarith
  have hrestart :=
    wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
      p u₀ (t := t) heta heta_one hTW hbound hreg hMChi hD hFD hB hUd hUdd
      hUddcont hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      hgrad_int (by simpa only [WeightedL2InitialCloseness] using hclose)
  exact weightedPopulationX_sq_integrable_global_chi_nonpos
    p hchi u₀ hu₀ ht hBlog heta heta_one hTW hbound hreg hlog
      hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
      hreact hreact_cont hgrad_int hrestart
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- For nonpositive sensitivity, exact-weight initial closeness propagates to
the current moving-frame slice of the canonical global population. -/
theorem
    wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_nonpos_of_initialCloseness
    (p : CMParams) (hchi : p.χ ≤ 0) (u₀ : WholeLineBUC)
    {eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hclose : WeightedL2InitialCloseness eta u₀.1 Uw) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |coMovingPath c (wholeLineCauchyGlobalU p u₀) t x - Uw x| ^ 2) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let datum := wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi
  have hMChi : MChi p ≤ M := by
    rw [MChi_eq_one_of_chi_nonpos p hchi]
    have hstable : 1 ≤ wholeLineCauchyStableCeiling p u₀ :=
      wholeLineCauchyStableCeiling_one_le hregime u₀
    unfold M wholeLineCauchyGlobalClamp
    linarith
  have hH : 0 ≤ H := by
    simpa only [H] using (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have hq : q ∈ Set.Icc (0 : ℝ) H := by
    constructor
    · simpa only [q] using (wholeLineCauchyGlobalLocalTime_pos p u₀ ht).le
    · exact (show q < H from by
        simpa only [q, H] using
          wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le).le
  have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |datum.1 x - Uw x| ^ 2) := by
    simpa only [datum] using
      wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
        p u₀ (t := t) heta heta_one hTW hbound hreg hMChi hD hFD hB
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
        hreact_cont hgrad_int
        (by simpa only [WeightedL2InitialCloseness] using hclose)
  let I : ℝ := ∫ x : ℝ, Real.exp (2 * eta * x) *
    |datum.1 x - Uw x| ^ 2
  let B₀ : ℝ := Real.sqrt I
  have hI : 0 ≤ I := by
    dsimp only [I]
    exact integral_nonneg fun x =>
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  have henergy : (∫ x : ℝ, Real.exp (2 * eta * x) *
      |datum.1 x - Uw x| ^ 2) ≤ B₀ ^ 2 := by
    change I ≤ (Real.sqrt I) ^ 2
    rw [Real.sq_sqrt hI]
  obtain ⟨F, hF, hfull⟩ :=
    exists_uniform_fullWeighted_mildFixedPoint_wave_value_hypotheses_finiteHorizon
      (M := M) (T := H) (eta := eta) (c := c) (B₀ := B₀)
      (D := D) (E := E) (Kflux := Kflux) (FD := FD) (B := B)
      p hH heta heta_one hB₀ datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata henergy
  have hlocal : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |coMovingPath c u q x - Uw x| ^ 2) := by
    exact (hfull q hq).1
  have hco : coMovingPath c (wholeLineCauchyGlobalU p u₀) t =
      coMovingPath c u q := by
    simpa only [u, Traj, q] using
      wholeLineCauchyGlobal_coMoving_eq_preferredTranslatedSegment
        p u₀ (c := c) ht
  simpa only [hco] using hlocal
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- At every prescribed positive time, the canonical negative-sensitivity
orbit lies above a patched plateau whose one coefficient satisfies both the
paper conditions and an arbitrary scaled-trap margin `Bfun`.

No whole-line positive floor is assumed: the physical datum supplies only
`StrictlyPositiveAtLeft`, which is preserved by the canonical segments. -/
theorem
    wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_neg
    (p : CMParams) (hchi : p.χ < 0)
    (Bfun : ℝ → ℝ) {Q c κ₁ eta cap t₀ : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hQ : 1 ≤ Q)
    (hκ₁ : kappa c < κ₁) (heta : kappa c < eta)
    (heta_one : eta < 1) (hcap : kappa c < cap)
    (hcapRange :
      cap ≤ min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1))
    (hα_le : p.α ≤ p.m + p.γ - 1)
    (ht₀ : 0 < t₀)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (htail : HasWaveRightTailAsymptotic c κ₁ U)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hu₀left : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ kappaTilde D : ℝ,
      kappa c < kappaTilde ∧
      kappaTilde < κ₁ ∧
      kappaTilde < eta ∧
      kappaTilde < cap ∧
      kappaTilde < 2 * kappa c ∧
      PaperLemma42ExactConditions p c (kappa c) kappaTilde Q ∧
      1 ≤ D ∧
      paperDMin p.χ Q (kappa c) kappaTilde p.m p.γ c < D ∧
      Bfun kappaTilde < D ∧
      (∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        constantSubsolutionThreshold p.χ (kappa c) kappaTilde D) ∧
      ∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        coMovingPath c (wholeLineCauchyGlobalU p u₀) t₀ x := by
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi.le
  have hbaseline : stabilitySpeedBaseline p ≤
      correctedCStarStar p p.χ :=
    correctedCStarStar_baseline_le p
  have hc_two : 2 < c :=
    two_lt_of_stabilitySpeedBaseline_lt hbaseline hc
  have hκ : 0 < kappa c := kappa_pos_of_two_lt hc_two
  have hκ_one : kappa c < 1 := kappa_lt_one_of_two_lt hc_two
  have hcκ : c = kappa c + (kappa c)⁻¹ :=
    (kappa_add_inv_eq_of_two_lt hc_two).symm
  have heta_pos : 0 < eta := hκ.trans heta
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave
      p (ne_of_lt hchi) hc hTW hbound hreg
  have hu2 : ContDiff ℝ 2
      (coMovingPath c (wholeLineCauchyGlobalU p u₀) t₀) :=
    wholeLineCauchyGlobalU_coMoving_contDiff_two_positive
      p hregime u₀ hu₀ ht₀
  have hW2 : Integrable (fun x =>
      weightedPopulation eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U t₀ x ^ 2) := by
    apply weightedPopulation_sq_integrable_of_weighted_difference
    exact
      wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_nonpos_of_initialCloseness
        (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi.le u₀ ht₀ heta_pos heta_one hTW hbound hreg hs.hD hs.hFD
          hs.hB hs.hUd hs.hUdd hs.hUddcont hs.hflux hs.hfluxd
          hs.hflux_has hs.hfluxd_cont hs.hreact hs.hreact_cont
          hs.hgrad_int hinitial
  have hWx2 : Integrable (fun x =>
      weightedPopulationX eta
        (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U t₀ x ^ 2) := by
    exact
      weightedPopulationX_sq_integrable_global_chi_nonpos_of_initialCloseness
        (Blog := 1) (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi.le u₀ hu₀ ht₀ hs.hBlog heta_pos heta_one hTW hbound
          hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd hs.hUddcont
          hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont hs.hreact
          hs.hreact_cont hs.hgrad_int hinitial
  obtain ⟨C, hC, henv⟩ :=
    exists_weightedDifference_pointwise_envelope_of_H1
      hu2 (hreg.U_contDiff_two hTW) hW2 hWx2
  have hwpos : ∀ x,
      0 < coMovingPath c (wholeLineCauchyGlobalU p u₀) t₀ x := by
    intro x
    exact wholeLineCauchyGlobal_pos_of_posAtBot
      p hregime u₀ hu₀ hu₀left ht₀ (x + c * t₀)
  let n := wholeLineCauchyGlobalIndex p u₀ t₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht₀.le,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht₀.le).le⟩
  have hglobalLeft : StrictlyPositiveAtLeft
      (wholeLineCauchyGlobalU p u₀ t₀) := by
    have hsegLeft :=
      (wholeLineCauchyGlobalDatum_segment_pos_and_left_of_posAtBot
        p hregime u₀ hu₀ hu₀left n).2.2 z
    have heq' : wholeLineCauchyGlobalU p u₀ t₀ =
        (wholeLineCauchyGlobalSegment p u₀ n z).1 := by
      funext x
      have heq := congrArg (fun w : WholeLineBUC => w.1 x)
        (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht₀.le)
      simpa [wholeLineCauchyGlobalU, n, q, z] using heq
    rw [heq']
    exact hsegLeft
  have hwleft : StrictlyPositiveAtLeft
      (coMovingPath c (wholeLineCauchyGlobalU p u₀) t₀) := by
    exact hglobalLeft.shift (c * t₀)
  exact exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
    p Bfun hκ hκ_one hκ₁ heta hcap hQ hcapRange hcκ hchi.le hα_le
      hu2.continuous hwpos hwleft hC henv htail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Near a positive global time, the moving-frame global orbit is the
phase-normalized preferred segment with its local time shifted by the segment
base time. -/
theorem wholeLineCauchyGlobal_coMoving_eventuallyEq_preferredTranslated
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {c t : ℝ} (ht : 0 < t) :
    let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
      wholeLineCauchyGlobalStep p u₀
    let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
    let u : ℝ → ℝ → ℝ := fun q x =>
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
    (fun s => coMovingPath c (wholeLineCauchyGlobalU p u₀) s)
      =ᶠ[nhds t] fun s => coMovingPath c u (s - a) := by
  dsimp only
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  let Base := wholeLineCauchyGlobalSegment p u₀
    (wholeLineCauchyGlobalIndex p u₀ t)
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun q x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
  filter_upwards [wholeLineCauchyGlobalBUC_eventuallyEq_preferred
      p hregime u₀ hu₀ ht] with s hs
  funext x
  have hsx := congrArg (fun w : WholeLineBUC => w.1 (x + c * s)) hs
  change wholeLineCauchyGlobalU p u₀ s (x + c * s) =
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj (s - a)).1
      (x + c * (s - a))
  rw [show Traj = wholeLineBUCTrajectorySpatialTranslate
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le d Base by
    simpa only [Traj, d, Base] using
      wholeLineCauchyGlobalPreferredTranslatedSegment_eq p u₀ c t]
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  simp only [wholeLineBUCTranslate_apply]
  have hd : d = c * a := by
    simp only [d, a, wholeLineCauchyGlobalPreferredSpatialShift]
  rw [hd, show x + c * (s - a) + c * a = x + c * s by ring]
  simpa only [wholeLineCauchyGlobalU, Base, a] using hsx
/-- Scalar weighted energies agree on the same preferred global chart. -/
theorem wholeLineCauchyGlobal_weightedEnergy_eventuallyEq_preferredTranslated
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {eta c t : ℝ} {U : ℝ → ℝ} (ht : 0 < t) :
    let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
      wholeLineCauchyGlobalStep p u₀
    let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
    let u : ℝ → ℝ → ℝ := fun q x =>
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
    (weightedEnergy eta c (wholeLineCauchyGlobalU p u₀) U)
      =ᶠ[nhds t] fun s => weightedEnergy eta c u U (s - a) := by
  dsimp only
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun q x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj q).1 x
  have hco := wholeLineCauchyGlobal_coMoving_eventuallyEq_preferredTranslated
    p hregime u₀ hu₀ (c := c) ht
  dsimp only at hco
  filter_upwards [hco] with s hs
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy weightedPopulation
  rw [hs]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- For strictly negative sensitivity, every admissible corrected weight has
a strictly dissipative natural weighted-energy inequality on a time tail.
The construction clamp of the global solution is absent from the resulting
coefficient. -/
theorem
    wholeLineCauchyGlobal_eventually_weightedEnergy_deriv_le_negative_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ M : ℝ, MChi p < M ∧
      weightQuadratic c (weightCommonA p M)
          (weightCommonB p M) eta < 0 ∧
      ∀ᶠ t in atTop, 0 < t ∧
        deriv (weightedEnergy eta c
          (wholeLineCauchyGlobalU p u₀) U) t ≤
          2 * weightQuadratic c (weightCommonA p M)
              (weightCommonB p M) eta *
            weightedEnergy eta c
              (wholeLineCauchyGlobalU p u₀) U t := by
  obtain ⟨M, hM, hquadratic⟩ :=
    exists_common_bound_gt_MChi_of_weight_window
      p hregime hc hroot hetaCap
  have hMone : 1 < M := by
    rw [hregime.MChi_eq_one_of_chi_neg hchi] at hM
    exact hM
  have htail :=
    wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
      p hchi.le u₀ hu₀ (M - 1) (by linarith)
  refine ⟨M, hM, hquadratic, ?_⟩
  filter_upwards [htail, eventually_gt_atTop (0 : ℝ)] with t ht htp
  refine ⟨htp, ?_⟩
  apply
    wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_natural
      p hchi u₀ hu₀ htp hM.le
  · intro x
    have hx := ht x
    linarith
  · exact hBlog
  · exact heta
  · exact heta_one
  · exact hetaCap
  · exact hc
  · exact hTW
  · exact hbound
  · exact hreg
  · exact hlog
  · exact hD
  · exact hFD
  · exact hB
  · exact hUd
  · exact hUdd
  · exact hUddcont
  · exact hflux
  · exact hfluxd
  · exact hflux_has
  · exact hfluxd_cont
  · exact hreact
  · exact hreact_cont
  · exact hgrad_int
  · exact hinitial
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The natural regularity capstone makes the full local weighted energy
differentiable at every strictly positive interior time. -/
theorem
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_differentiableAt_natural
    (p : CMParams)
    {M T t Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht0 : 0 < t) (htT : t < T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - U y| ^ 2)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    DifferentiableAt ℝ (weightedEnergy eta c u U) t := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  obtain ⟨_hu2, hhalf, _hdiff, _hWx2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_natural
      p hM hT ht0 htT hBlog heta heta_one hetaCap u₀ hsmall hstrip
        hchi hc hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata_full
  have henergy : HasDerivAt (weightedEnergy eta c u U)
      (2 * ∫ x : ℝ,
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationT eta
            (coMovingMaterialTime c u) t x) t := by
    exact hhalf.const_mul 2
  exact henergy.differentiableAt
/-- The canonical global weighted energy is differentiable at every strictly
positive time.  The proof uses the phase-normalized preferred segment, so no
spurious exponential phase factor appears. -/
theorem wholeLineCauchyGlobal_weightedEnergy_differentiableAt_positive_natural
    (p : CMParams) (hchi : p.χ < 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hBlog : 0 ≤ Blog)
    (heta : 0 < eta) (heta_one : eta < 1)
    (hetaCap : eta < stabilityWeightCap p)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    DifferentiableAt ℝ (weightedEnergy eta c
      (wholeLineCauchyGlobalU p u₀) U) t := by
  let M₀ := wholeLineCauchyGlobalClamp p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let a := (wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let d := wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t
  let Base := wholeLineCauchyGlobalSegment p u₀
    (wholeLineCauchyGlobalIndex p u₀ t)
  let datum := wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t
  let Traj := wholeLineCauchyGlobalPreferredTranslatedSegment p u₀ c t
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
  have hchi_le : p.χ ≤ 0 := hchi.le
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi_le
  have hM₀ : 0 ≤ M₀ := (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hH : 0 ≤ H := (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have hq0 : 0 < q := by
    simpa only [q] using wholeLineCauchyGlobalLocalTime_pos p u₀ ht
  have hqH : q < H := by
    simpa only [q, H] using
      wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht.le
  have hMChi₀ : MChi p ≤ M₀ := by
    rw [MChi_eq_one_of_chi_nonpos p hchi_le]
    have hstable : 1 ≤ wholeLineCauchyStableCeiling p u₀ :=
      wholeLineCauchyStableCeiling_one_le hregime u₀
    unfold M₀ wholeLineCauchyGlobalClamp
    linarith
  have hstrip : ∀ z : Set.Icc (0 : ℝ) H, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM₀ hH datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) z).1 x ∈
          Set.Icc (0 : ℝ) M₀ := by
    intro z x
    have hbase :=
      (wholeLineCauchyGlobalDatum_segment_bounds p hregime u₀ hu₀
        (wholeLineCauchyGlobalIndex p u₀ t)).2.1 z (x + d)
    change (Traj z).1 x ∈ Set.Icc (0 : ℝ) M₀
    rw [show Traj = wholeLineBUCTrajectorySpatialTranslate hH d Base by
      simpa only [Traj, d, Base, hH] using
        wholeLineCauchyGlobalPreferredTranslatedSegment_eq p u₀ c t]
    simpa only [wholeLineBUCTrajectorySpatialTranslate_apply,
      M₀, H, d, Base] using hbase
  have hdata : Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
      |datum.1 x - U x| ^ 2) := by
    simpa only [datum] using
      wholeLineCauchyGlobalPreferredTranslatedDatum_fullWeightedL2_integrable_wave
        p u₀ (t := t) heta heta_one hTW hbound hreg hMChi₀ hD hFD hB
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
        hreact_cont hgrad_int
        (by simpa only [WeightedL2InitialCloseness] using hinitial)
  have hlocal : DifferentiableAt ℝ
      (weightedEnergy eta c u U) q := by
    exact (wholeLineCauchyBUCMildFixedPoint_weightedEnergy_differentiableAt_natural
              p hM₀ hH hq0 hqH hBlog heta heta_one hetaCap datum
                (wholeLineCauchyGlobalSegmentTime_rate p u₀) hstrip
                (ne_of_lt hchi) hc hTW hbound hreg hMChi₀ hlog hD hFD hB
                hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
                hreact_cont hgrad_int hdata)
  have hshift : DifferentiableAt ℝ
      (fun s => weightedEnergy eta c u U (s - a)) t := by
    have hcomp := hlocal.comp t (differentiableAt_id.sub_const a)
    exact hcomp
  have henergy :=
    wholeLineCauchyGlobal_weightedEnergy_eventuallyEq_preferredTranslated
      p hregime u₀ hu₀ (eta := eta) (c := c) (U := U) ht
  dsimp only at henergy
  exact henergy.differentiableAt_iff.mpr hshift
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- For strictly negative sensitivity, the canonical whole-line Cauchy orbit
converges to the reference wave in the admissible exponentially weighted L2
moving frame. -/
theorem wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_neg_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U := by
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave p (ne_of_lt hchi) hc hTW hbound hreg
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  obtain ⟨M, _hM, hquadratic, htail⟩ :=
    wholeLineCauchyGlobal_eventually_weightedEnergy_deriv_le_negative_natural
      (Blog := 1) (D := concreteLu p)
      (E := waveSecondDerivativeBound p c)
      (Kflux := waveFluxBound p)
      (FD := waveFluxDerivativeBound p)
      (B := waveShiftedReactionBound p)
      p hregime hchi u₀ hu₀ hroot hetaCap hs.hBlog heta heta_one
        hc hTW hbound hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd
        hs.hUddcont hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont
        hs.hreact hs.hreact_cont hs.hgrad_int hinitial
  let C : ℝ := 2 * weightQuadratic c
    (weightCommonA p M) (weightCommonB p M) eta
  have hC : C < 0 := by
    dsimp only [C]
    linarith
  have hgrowth : ∀ᶠ t in atTop,
      deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t ≤
        C * weightedEnergy eta c
          (wholeLineCauchyGlobalU p u₀) U t := by
    filter_upwards [htail] with t ht
    simpa only [C] using ht.2
  have hdiff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t := by
    intro t ht
    exact
      wholeLineCauchyGlobal_weightedEnergy_differentiableAt_positive_natural
        (Blog := 1) (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi u₀ hu₀ ht hs.hBlog heta heta_one hetaCap hc hTW hbound
          hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd hs.hUddcont
          hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont hs.hreact
          hs.hreact_cont hs.hgrad_int hinitial
  have hcont : ContinuousOn
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt
      (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U)
      (deriv (weightedEnergy eta c
        (wholeLineCauchyGlobalU p u₀) U) t) t := by
    intro t ht
    exact (hdiff t ht).hasDerivAt
  have henergy_int : ∀ᶠ t in atTop, Integrable (fun z : ℝ =>
      Real.exp (2 * eta * z) *
        |wholeLineCauchyGlobalU p u₀ t (z + c * t) - U z| ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [coMovingPath] using
      (wholeLineCauchyGlobal_fullWeightedL2_integrable_wave_chi_nonpos_of_initialCloseness
        (D := concreteLu p)
        (E := waveSecondDerivativeBound p c)
        (Kflux := waveFluxBound p)
        (FD := waveFluxDerivativeBound p)
        (B := waveShiftedReactionBound p)
        p hchi.le u₀ ht heta heta_one hTW hbound hreg hs.hD hs.hFD
          hs.hB hs.hUd hs.hUdd hs.hUddcont hs.hflux hs.hfluxd
          hs.hflux_has hs.hfluxd_cont hs.hreact hs.hreact_cont
          hs.hgrad_int hinitial)
  exact CoMovingWeightedL2Convergence.of_weightedEnergy_eventual_decay
    hC hcont hderiv hgrowth henergy_int
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Set
noncomputable section
namespace Chemotaxis.Paper1
/-- On the closed second half of segment `n`, the glued global trajectory is
exactly that segment.  The endpoint `r = step` uses the overlap with segment
`n+1`, rather than an invalid closed-cell specialization of an `Ico` lemma. -/
theorem wholeLineCauchyGlobalBUC_eq_segment_second_half_closed
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrstep : r ≤ wholeLineCauchyGlobalStep p u₀) :
    wholeLineCauchyGlobalBUC p u₀
        (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r) =
      wholeLineCauchyGlobalSegment p u₀ n
        ⟨wholeLineCauchyGlobalStep p u₀ + r,
          add_nonneg (wholeLineCauchyGlobalStep_pos p u₀).le hr0,
          by
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith⟩ := by
  let step := wholeLineCauchyGlobalStep p u₀
  have hstep : 0 < step := wholeLineCauchyGlobalStep_pos p u₀
  rcases lt_or_eq_of_le hrstep with hrlt | rfl
  · have htcell : ((n : ℝ) + 1) * step + r ∈
        Set.Ico (((n + 1 : ℕ) : ℝ) * step)
          ((((n + 1 : ℕ) : ℝ) + 1) * step) := by
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
    have hcell := wholeLineCauchyGlobalBUC_eq_preferred_on_cell
      p u₀ (n + 1) htcell
    have hpred : (n + 1).pred = n := by rfl
    rw [hpred] at hcell
    have hlocal : ((n : ℝ) + 1) * step + r - (n : ℝ) * step =
        step + r := by ring
    rw [hlocal] at hcell
    rw [hcell]
    exact wholeLineBUCTrajectoryExtend_eq
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le _
        ⟨add_nonneg hstep.le hr0,
          by
            dsimp only [step]
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith⟩
  · have htcell : ((n : ℝ) + 1) * step + step ∈
        Set.Ico (((n + 2 : ℕ) : ℝ) * step)
          ((((n + 2 : ℕ) : ℝ) + 1) * step) := by
      constructor
      · push_cast
        nlinarith
      · push_cast
        nlinarith
    have hcell := wholeLineCauchyGlobalBUC_eq_preferred_on_cell
      p u₀ (n + 2) htcell
    have hpred : (n + 2).pred = n + 1 := by rfl
    rw [hpred] at hcell
    have hlocal : ((n : ℝ) + 1) * step + step -
        ((n + 1 : ℕ) : ℝ) * step = step := by
      push_cast
      ring
    rw [hlocal] at hcell
    have hover := wholeLineCauchyGlobalSegment_overlap_apply
      p hregime u₀ hu₀ n hstep.le le_rfl
    rw [hover]
    rw [hcell]
    exact wholeLineBUCTrajectoryExtend_eq
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le _
        ⟨hstep.le,
          by
            dsimp only [step]
            rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
            linarith⟩
/-- The phase-normalized fixed point on the second half of restart `n` is
the global co-moving slice at the corresponding absolute time. -/
theorem wholeLineCauchyGlobal_coMoving_eq_translatedSegment_second_half_closed
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrstep : r ≤ wholeLineCauchyGlobalStep p u₀) :
    let datum := wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n
    let Traj := wholeLineCauchyBUCMildFixedPoint p
      (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le datum
      (wholeLineCauchyGlobalSegmentTime_rate p u₀)
    let q : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1
          (x + c * s)
    (fun x => wholeLineCauchyGlobalU p u₀
        (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
        (x + c * (((n : ℝ) + 1) *
          wholeLineCauchyGlobalStep p u₀ + r))) =
      q (wholeLineCauchyGlobalStep p u₀ + r) := by
  dsimp only
  let step := wholeLineCauchyGlobalStep p u₀
  let H := wholeLineCauchyGlobalSegmentTime p u₀
  let d := c * ((n : ℝ) * step)
  let z : Set.Icc (0 : ℝ) H :=
    ⟨step + r, add_nonneg (wholeLineCauchyGlobalStep_pos p u₀).le hr0,
      by
        dsimp only [H, step]
        rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
        linarith⟩
  have hext : wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyBUCMildFixedPoint p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n)
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)) (step + r) =
      wholeLineCauchyBUCMildFixedPoint p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) z := by
    exact wholeLineBUCTrajectoryExtend_eq
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le _ z.2
  have htranslate :
      wholeLineCauchyBUCMildFixedPoint p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
          (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n)
          (wholeLineCauchyGlobalSegmentTime_rate p u₀) =
        wholeLineBUCTrajectorySpatialTranslate
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le d
          (wholeLineCauchyGlobalSegment p u₀ n) := by
    dsimp only [d, step, wholeLineCauchyGlobalTranslatedDatumIndex,
      wholeLineCauchyGlobalSegment]
    exact wholeLineCauchyBUCMildFixedPoint_spatialTranslate p
      (wholeLineCauchyGlobalClamp_pos p u₀).le
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalDatum p u₀ n)
      (wholeLineCauchyGlobalSegmentTime_rate p u₀)
  funext x
  rw [show wholeLineCauchyGlobalU p u₀
      (((n : ℝ) + 1) * step + r) =
        (wholeLineCauchyGlobalBUC p u₀
          (((n : ℝ) + 1) * step + r)).1 by rfl]
  rw [wholeLineCauchyGlobalBUC_eq_segment_second_half_closed
    p hregime u₀ hu₀ n hr0 hrstep]
  rw [hext, htranslate]
  simp only [wholeLineBUCTrajectorySpatialTranslate_apply]
  congr 1
  dsimp only [d, step]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A nonpositive-sensitivity orbit converging in the exact moving-frame
weight has one scaled paper-trap constant on every sufficiently late closed
global restart window. -/
theorem exists_eventual_common_global_inTimeWaveTrapSet_chi_nonpos
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hkappa : 0 < kappa c) (hkappaEta : kappa c ≤ eta)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) Uw) :
    ∃ N : ℕ, ∃ Q : ℝ, 1 ≤ Q ∧
      ∀ n : ℕ, N ≤ n →
        InTimeWaveTrapSet (kappa c) Q
          (wholeLineCauchyGlobalStep p u₀)
          (fun r x => wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r))) := by
  obtain ⟨N, Q, hQ, htrap⟩ :=
    exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
      p hchi u₀ hu₀ hBlog heta heta_one hkappa hkappaEta
        hTW hbound hreg hlog hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
        hgrad_int hconv
  refine ⟨N, Q, hQ, ?_⟩
  intro n hn r hr
  let datum := wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n
  let Traj := wholeLineCauchyBUCMildFixedPoint p
    (wholeLineCauchyGlobalClamp_pos p u₀).le
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le datum
    (wholeLineCauchyGlobalSegmentTime_rate p u₀)
  let q : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1
        (x + c * s)
  have hglobal :
      (fun x => wholeLineCauchyGlobalU p u₀
        (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
        (x + c * (((n : ℝ) + 1) *
          wholeLineCauchyGlobalStep p u₀ + r))) =
        q (wholeLineCauchyGlobalStep p u₀ + r) :=
    wholeLineCauchyGlobal_coMoving_eq_translatedSegment_second_half_closed
      p (WholeLineCauchyCeilingRegime.of_nonpositive hchi) u₀ hu₀ c n
        hr.1 hr.2
  change
    IsCUnifBdd (fun x => wholeLineCauchyGlobalU p u₀
      (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
      (x + c * (((n : ℝ) + 1) *
        wholeLineCauchyGlobalStep p u₀ + r))) ∧
      ∀ x, 0 ≤ wholeLineCauchyGlobalU p u₀
        (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
        (x + c * (((n : ℝ) + 1) *
          wholeLineCauchyGlobalStep p u₀ + r)) ∧
        wholeLineCauchyGlobalU p u₀
          (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
          (x + c * (((n : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀ + r)) ≤
          scaledUpperBarrier (kappa c) Q x
  have hlocal := htrap n hn r hr
  constructor
  · rw [hglobal]
    exact hlocal.1
  · intro x
    have hx := congrFun hglobal x
    rw [hx]
    exact hlocal.2 x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Set
noncomputable section
namespace Chemotaxis.Paper1
/-- If a stationary lower plateau is seeded at the first late canonical
seam, and every subsequent closed global window has the same scaled trap,
then the plateau remains below the canonical global co-moving orbit on every
one of those windows. -/
theorem
    wholeLineCauchyGlobal_ge_lowerBarrierPlateau_on_all_late_windows_chiNonpos
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {N : ℕ} {c kappa kappaTilde D Q : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      constantSubsolutionThreshold p.χ kappa kappaTilde D)
    (htrap : ∀ n : ℕ, N ≤ n →
      InTimeWaveTrapSet kappa Q
        (wholeLineCauchyGlobalStep p u₀)
        (fun r x => wholeLineCauchyGlobalU p u₀
          (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
          (x + c * (((n : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀ + r))))
    (hseed : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀
        (((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀)
        (x + c * (((N : ℝ) + 1) *
          wholeLineCauchyGlobalStep p u₀))) :
    ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r)) := by
  let step := wholeLineCauchyGlobalStep p u₀
  have hstep : 0 < step := by
    simpa only [step] using wholeLineCauchyGlobalStep_pos p u₀
  have hind : ∀ k : ℕ,
      ∀ r ∈ Set.Icc (0 : ℝ) step, ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            ((((N + k : ℕ) : ℝ) + 1) * step + r)
            (x + c * ((((N + k : ℕ) : ℝ) + 1) * step + r)) := by
    intro k
    induction k with
    | zero =>
        have ht₀ : 0 < ((N : ℝ) + 1) * step := by
          have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
          positivity
        have hwindow :=
          wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
            p hchi u₀ hu₀ ht₀ hstep hcond hQ hD hD1 hplateau
              (by simpa only [step] using htrap N le_rfl)
              (by simpa only [step] using hseed)
        simpa only [Nat.add_zero, step] using hwindow
    | succ k ih =>
        have hNkSucc : N ≤ N + k.succ := Nat.le_add_right N k.succ
        have hseam : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
            wholeLineCauchyGlobalU p u₀
              ((((N + k.succ : ℕ) : ℝ) + 1) * step)
              (x + c * ((((N + k.succ : ℕ) : ℝ) + 1) * step)) := by
          intro x
          have hend := ih step ⟨hstep.le, le_rfl⟩ x
          have htime :
              ((((N + k : ℕ) : ℝ) + 1) * step + step) =
                (((((N + k.succ : ℕ) : ℝ) + 1) * step)) := by
            push_cast
            ring
          simpa only [htime] using hend
        have ht₀ : 0 < (((N + k.succ : ℕ) : ℝ) + 1) * step := by
          have hNk0 : 0 ≤ ((N + k.succ : ℕ) : ℝ) := Nat.cast_nonneg _
          positivity
        have hwindow :=
          wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiNonpos_scaled
            p hchi u₀ hu₀ ht₀ hstep hcond hQ hD hD1 hplateau
              (by simpa only [step] using htrap (N + k.succ) hNkSucc)
              hseam
        simpa only [step] using hwindow
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [step] using hind k
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical strictly negative-sensitivity orbit admits one stationary
positive lower plateau on every sufficiently late closed restart window.

The coefficient-one conditions used by the subsolution operator and the
amplitude-`Q` trap are kept separate.  In particular, the seed is asked to
dominate `paperScaledDMin p Q ...`, not merely the normalized `paperDMin`.
-/
theorem
    wholeLineCauchyGlobal_exists_persistent_lowerBarrierPlateau_chi_neg_natural
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hu₀left : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ N : ℕ, ∃ kappaTilde D Q : ℝ,
      1 ≤ Q ∧
      kappa c < kappaTilde ∧
      kappaTilde < kappaOne ∧
      kappaTilde < eta ∧
      PaperLemma42ExactConditions p c (kappa c) kappaTilde 1 ∧
      1 ≤ D ∧
      paperScaledDMin p Q (kappa c) kappaTilde c < D ∧
      (∀ x, lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        constantSubsolutionThreshold p.χ (kappa c) kappaTilde D) ∧
      ∀ n : ℕ, N ≤ n →
        ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
          lowerBarrierPlateau (kappa c) kappaTilde D x ≤
            wholeLineCauchyGlobalU p u₀
              (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
              (x + c * (((n : ℝ) + 1) *
                wholeLineCauchyGlobalStep p u₀ + r)) := by
  have hbaseline : stabilitySpeedBaseline p ≤
      correctedCStarStar p p.χ :=
    correctedCStarStar_baseline_le p
  have hc_two : 2 < c :=
    two_lt_of_stabilitySpeedBaseline_lt hbaseline hc
  have hkappa : 0 < kappa c := kappa_pos_of_two_lt hc_two
  have hkappa_one : kappa c < 1 := kappa_lt_one_of_two_lt hc_two
  have hkappa_eta : kappa c < eta :=
    ((weightConcreteStabilityBudget p hregime).kappa_le_rootMinus hc).trans_lt
      hroot
  have heta : 0 < eta := hkappa.trans hkappa_eta
  have heta_one : eta < 1 := by
    have hcap_one : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap_one
  have hbound : HasWaveUpperTailBound p c U :=
    hstrict.hasWaveUpperTailBound
  have hs : WaveStaticNaturalData p c U V :=
    waveStaticNaturalData_of_wave p (ne_of_lt hchi) hc hTW hbound hreg
  have hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U :=
    wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_neg_natural
      p hregime hchi hc hTW hbound hreg hroot hetaCap u₀ hu₀ hinitial
  obtain ⟨N, Q, hQ, htrap⟩ :=
    exists_eventual_common_global_inTimeWaveTrapSet_chi_nonpos
      (Blog := 1) (D := concreteLu p)
      (E := waveSecondDerivativeBound p c)
      (Kflux := waveFluxBound p)
      (FD := waveFluxDerivativeBound p)
      (B := waveShiftedReactionBound p)
      p hchi.le u₀ hu₀ hs.hBlog heta heta_one hkappa hkappa_eta.le
        hTW hbound hreg hs.hlog hs.hD hs.hFD hs.hB hs.hUd hs.hUdd
        hs.hUddcont hs.hflux hs.hfluxd hs.hflux_has hs.hfluxd_cont
        hs.hreact hs.hreact_cont hs.hgrad_int hconv
  let cap : ℝ := min ((1 + p.α) * kappa c)
    (min (p.m * kappa c + 1 / 2) 1)
  have hkappa_cap : kappa c < cap := by
    dsimp only [cap]
    apply lt_min
    · nlinarith [p.hα]
    · apply lt_min
      · nlinarith [p.hm, hkappa]
      · exact hkappa_one
  have hcapRange :
      cap ≤ min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1) := le_rfl
  let step := wholeLineCauchyGlobalStep p u₀
  have hstep : 0 < step := by
    simpa only [step] using wholeLineCauchyGlobalStep_pos p u₀
  let t₀ : ℝ := ((N : ℝ) + 1) * step
  have ht₀ : 0 < t₀ := by
    dsimp only [t₀]
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    positivity
  obtain ⟨kappaTilde, D, hkappaTilde, hkappaTildeOne,
      hkappaTildeEta, _hkappaTildeCap, _hkappaTildeTwo,
      hcondQ, hD1, _hDnormalized, hDscaled, hplateau, hseed⟩ :=
    wholeLineCauchyGlobal_exists_compatible_lowerBarrierPlateau_seed_at_time_chi_neg
      p hchi
      (fun kappaTilde =>
        paperScaledDMin p Q (kappa c) kappaTilde c)
      hc hQ hkappaOne hkappa_eta heta_one hkappa_cap hcapRange
        hregime.alpha_le ht₀ hTW hbound hreg htail u₀ hu₀ hu₀left hinitial
  have hcondOne : PaperLemma42ExactConditions
      p c (kappa c) kappaTilde 1 :=
    { hκ0 := hcondQ.hκ0
      hκ1 := hcondQ.hκ1
      hgap := hcondQ.hgap
      hrange := hcondQ.hrange
      hM := le_rfl
      hc := hcondQ.hc
      hχ := hcondQ.hχ
      hα_le := hcondQ.hα_le }
  have hseed' : ∀ x,
      lowerBarrierPlateau (kappa c) kappaTilde D x ≤
        wholeLineCauchyGlobalU p u₀
          (((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀)
          (x + c * (((N : ℝ) + 1) *
            wholeLineCauchyGlobalStep p u₀)) := by
    simpa only [coMovingPath, t₀, step] using hseed
  have hpersist :=
    wholeLineCauchyGlobal_ge_lowerBarrierPlateau_on_all_late_windows_chiNonpos
      p hchi.le u₀ hu₀ hcondOne hQ hDscaled hD1 hplateau htrap hseed'
  exact ⟨N, kappaTilde, D, Q, hQ, hkappaTilde, hkappaTildeOne,
    hkappaTildeEta, hcondOne, hD1, hDscaled, hplateau, hpersist⟩
/-- Every time after the first late seam belongs to one of the canonical
closed windows used by the plateau induction. -/
theorem exists_canonical_closed_window_coordinates
    {delta t : ℝ} (hdelta : 0 < delta) (N : ℕ)
    (ht : ((N : ℝ) + 1) * delta ≤ t) :
    ∃ n : ℕ, N ≤ n ∧ ∃ r ∈ Set.Icc (0 : ℝ) delta,
      t = ((n : ℝ) + 1) * delta + r := by
  let k : ℕ := Nat.floor (t / delta)
  have ht0 : 0 ≤ t := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    exact (mul_nonneg (by linarith) hdelta.le).trans ht
  have hratio0 : 0 ≤ t / delta := div_nonneg ht0 hdelta.le
  have hklo : (k : ℝ) ≤ t / delta := by
    simpa only [k] using Nat.floor_le hratio0
  have hkhi : t / delta < (k : ℝ) + 1 := by
    simpa only [k] using Nat.lt_floor_add_one (t / delta)
  have hkNat : N + 1 ≤ k := by
    apply Nat.le_floor
    exact (le_div_iff₀ hdelta).2 (by
      simpa only [Nat.cast_add, Nat.cast_one] using ht)
  have hkpos : 0 < k :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.succ_le_succ (Nat.zero_le N)) hkNat)
  let n : ℕ := k.pred
  have hn : N ≤ n := by
    apply Nat.le_pred_of_lt
    exact (Nat.lt_succ_self N).trans_le hkNat
  have hnk : n + 1 = k := by
    dsimp only [n]
    simpa only [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hkpos
  let r : ℝ := t - (k : ℝ) * delta
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    exact sub_nonneg.mpr ((le_div_iff₀ hdelta).1 hklo)
  have hrlt : r < delta := by
    dsimp only [r]
    have := (div_lt_iff₀ hdelta).1 hkhi
    nlinarith
  refine ⟨n, hn, r, ⟨hr0, hrlt.le⟩, ?_⟩
  have hnkReal : (n : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast hnk
  rw [hnkReal]
  dsimp only [r]
  ring
/-- A windowwise lower comparison is automatically an all-real-time lower
comparison after the first late seam. -/
theorem wholeLineCauchyGlobal_ge_lowerBarrierPlateau_of_late_time
    (p : CMParams) (u₀ : WholeLineBUC)
    {N : ℕ} {c kappa kappaTilde D t : ℝ}
    (hpersist : ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r)))
    (ht : ((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ ≤ t) (x : ℝ) :
    lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀ t (x + c * t) := by
  obtain ⟨n, hn, r, hr, htime⟩ :=
    exists_canonical_closed_window_coordinates
      (wholeLineCauchyGlobalStep_pos p u₀) N ht
  rw [htime]
  exact hpersist n hn r hr x
/-- A persistent positive plateau gives a fixed positive spatial floor on a
fixed left half-line at every sufficiently late real time. -/
theorem wholeLineCauchyGlobal_eventual_coMoving_left_floor_of_persistent_plateau
    (p : CMParams) (u₀ : WholeLineBUC)
    {N : ℕ} {c kappa kappaTilde D : ℝ}
    (hkappa : 0 < kappa) (hgap : kappa < kappaTilde) (hD : 1 ≤ D)
    (hpersist : ∀ n : ℕ, N ≤ n →
      ∀ r ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalStep p u₀), ∀ x,
        lowerBarrierPlateau kappa kappaTilde D x ≤
          wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + r)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + r))) :
    ∃ T R d : ℝ, 0 < d ∧
      ∀ t, T ≤ t → ∀ x, x ≤ R →
        d ≤ wholeLineCauchyGlobalU p u₀ t (x + c * t) := by
  let T : ℝ := ((N : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀
  let R : ℝ := lowerBarrierXPlus kappa kappaTilde D
  let d : ℝ := lowerBarrierRaw kappa kappaTilde D R
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hdpos : 0 < d := by
    simpa only [d, R] using
      lowerBarrierRaw_pos_at_xplus hkappa (sub_pos.mpr hgap) hDpos
  refine ⟨T, R, d, hdpos, ?_⟩
  intro t ht x hx
  have hlate := wholeLineCauchyGlobal_ge_lowerBarrierPlateau_of_late_time
    p u₀ hpersist (by simpa only [T] using ht) x
  rw [lowerBarrierPlateau_eq_const_of_le (by simpa only [R] using hx)] at hlate
  simpa only [d, R] using hlate
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Algebraic fixed-point expansion of the paper wave operator at a positive
population value.  This is the exact nondivergence form consumed by the
buffered half-line comparison. -/
theorem paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos
    (p : CMParams) {c : ℝ} {q : ℝ → ℝ} {x : ℝ}
    (hqx : 0 < q x) :
    paperWaveOperator p c q q x =
      iteratedDeriv 2 q x + c * deriv q x -
        p.χ *
          (p.m * (q x) ^ (p.m - 1) * deriv q x *
              deriv (frozenElliptic p q) x +
            (q x) ^ p.m *
              (frozenElliptic p q x - (q x) ^ p.γ)) +
        reactionFun p.α (q x) := by
  have hpow_m : (q x) ^ p.m = q x * (q x) ^ (p.m - 1) := by
    calc
      (q x) ^ p.m = (q x) ^ (1 + (p.m - 1)) := by congr 1; ring
      _ = (q x) ^ (1 : ℝ) * (q x) ^ (p.m - 1) := by
        rw [Real.rpow_add hqx]
      _ = q x * (q x) ^ (p.m - 1) := by rw [Real.rpow_one]
  have hpow_tail :
      q x * (q x) ^ (p.m + p.γ - 1) =
        (q x) ^ p.m * (q x) ^ p.γ := by
    calc
      q x * (q x) ^ (p.m + p.γ - 1) =
          (q x) ^ (1 : ℝ) * (q x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
      _ = (q x) ^ ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hqx]
      _ = (q x) ^ (p.m + p.γ) := by congr 1; ring
      _ = (q x) ^ p.m * (q x) ^ p.γ := by
            rw [Real.rpow_add hqx]
  unfold paperWaveOperator reactionFun
  dsimp only
  linear_combination
    p.χ * frozenElliptic p q x * hpow_m + p.χ * hpow_tail
/-- A persistent positive buffer and an initial left-half-line floor force
eventual convergence from below to every lower target.  This is the
all-positive-time wrapper around the finite-slab buffered comparison. -/
theorem eventually_leftHalfLine_ge_of_buffered_chiNegKPP
    (p : CMParams) (hchi : p.χ ≤ 0)
    {x₀ R c M C L₀ L : ℝ} {q : ℝ → ℝ → ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hC : 0 < C) (hCL : C < L) (hL1 : L < 1) (hLM : L ≤ M)
    (hL₀L : L₀ < L)
    (hdefectSmall :
      (-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ) <
        C * (1 - L ^ p.α))
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hqrange : ∀ t, 0 ≤ t → ∀ x, q t x ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, C ≤ q 0 x)
    (hbuffer : ∀ t, 0 ≤ t →
      ∀ x ∈ Set.Icc x₀ (x₀ + R), L ≤ q t x)
    (htimeq : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, 0 < t →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (hpdeq : ∀ ⦃t x : ℝ⦄, 0 < t → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x)) :
    ∃ S : ℝ, 0 ≤ S ∧
      ∀ t, S ≤ t → ∀ x ∈ Set.Iic x₀, L₀ < q t x := by
  let H : ℝ :=
    (-p.χ) * M ^ p.m * (Real.exp (-R) / 2 * M ^ p.γ)
  let lam : ℝ := chiNegKPPFloorRate p.α C L H
  have hlam : 0 < lam := by
    exact chiNegKPPFloorRate_pos hCL (by simpa [H] using hdefectSmall)
  have htend : Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) :=
    chiZeroKPPFloor_tendsto_target hlam
  have hIoi : Set.Ioi L₀ ∈ nhds L := Ioi_mem_nhds hL₀L
  obtain ⟨S, hfloor⟩ := eventually_atTop.1 (htend.eventually hIoi)
  refine ⟨max S 0, le_max_right _ _, ?_⟩
  intro t ht x hx
  have ht0 : 0 ≤ t := (le_max_right S 0).trans ht
  have hSt : S ≤ t := (le_max_left S 0).trans ht
  have hT : 0 < t + 1 := by linarith
  have hcomp := leftHalfLine_ge_chiNegKPPFloor_of_buffer
    (T := t + 1) (q := q) p hchi hT hR hM hC hCL hL1 hLM
      hdefectSmall hcontq
      (fun s hs y => hqrange s hs.1 y) hinit
      (fun s hs y hy => hbuffer s hs.1 y hy)
      (fun _s _y hs => htimeq hs.1)
      (fun _s _y hs => hspace1q hs.1)
      (fun _s _y hs => hspace2q hs.1)
      (fun _s _y hs hy => hpdeq hs.1 hy)
  exact (hfloor t hSt).trans_le
    (hcomp t ⟨ht0, by linarith⟩ x hx)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ < 0)
    {c eta kappaOne : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hstrict : HasStrictWaveUpperTailBound p c U)
    (hkappaOne : kappa c < kappaOne)
    (hkappaOne_one : kappaOne < 1)
    (htail : HasWaveRightTailAsymptotic c kappaOne U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    UniformCoMovingLeftEquilibriumConvergence c
      (wholeLineCauchyGlobalU p u₀) := by
  let hceiling : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi.le
  have hbaseline : stabilitySpeedBaseline p ≤
      correctedCStarStar p p.χ :=
    correctedCStarStar_baseline_le p
  have hc_two : 2 < c :=
    two_lt_of_stabilitySpeedBaseline_lt hbaseline hc
  have hkappa : 0 < kappa c := kappa_pos_of_two_lt hc_two
  have heta : 0 < eta :=
    ((weightConcreteStabilityBudget p hregime).rootMinus_pos hc).trans hroot
  have hweighted : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U :=
    wholeLineCauchyGlobal_coMovingWeightedL2Convergence_chi_neg_natural
      p hregime hchi hc hTW hstrict.hasWaveUpperTailBound hreg
        hroot hetaCap u₀ hu₀ hinitial
  have hmod : EventuallyUniformMovingFrameSpatialModulus 0
      (coMovingPath c (wholeLineCauchyGlobalU p u₀)) U :=
    wholeLineCauchyGlobal_eventuallyUniformMovingFrameSpatialModulus
      p hceiling u₀ hu₀ c hTW hreg
  obtain ⟨N, kappaTilde, D, Q, hQ, hkappaTilde,
      _hkappaTildeOne, _hkappaTildeEta, _hcond, hD,
      _hDscaled, _hplateau, hpersist⟩ :=
    wholeLineCauchyGlobal_exists_persistent_lowerBarrierPlateau_chi_neg_natural
      p hregime hchi hc hTW hreg hstrict hkappaOne hkappaOne_one htail
        hroot hetaCap u₀ hu₀ hleft hinitial
  obtain ⟨Tleft, Rleft, d, hd, hleftFloor⟩ :=
    wholeLineCauchyGlobal_eventual_coMoving_left_floor_of_persistent_plateau
      p u₀ hkappa hkappaTilde hD hpersist
  intro epsilon hepsilon
  let e : ℝ := min (epsilon / 4) (1 / 4)
  let L₀ : ℝ := 1 - 2 * e
  let L : ℝ := 1 - e
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (by positivity) (by norm_num)
  have he_eps : e ≤ epsilon / 4 := by
    dsimp [e]
    exact min_le_left _ _
  have he_quarter : e ≤ 1 / 4 := by
    dsimp [e]
    exact min_le_right _ _
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL₀L : L₀ < L := by dsimp [L₀, L]; linarith
  have hL1 : L < 1 := by dsimp [L]; linarith
  let M : ℝ := max 1 ‖u₀‖
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left 1 ‖u₀‖)
  have hLM : L ≤ M :=
    (le_of_lt hL1).trans (le_max_left 1 ‖u₀‖)
  let C : ℝ := min (d / 2) (L / 2)
  have hC : 0 < C := by
    dsimp [C]
    exact lt_min (by positivity) (by positivity)
  have hCL : C < L := by
    have hCle : C ≤ L / 2 := by
      dsimp [C]
      exact min_le_right _ _
    linarith
  have hLpow1 : L ^ p.α < 1 := by
    have halphaPos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow hLpos.le hL1 halphaPos
  have hbudget : 0 < C * (1 - L ^ p.α) :=
    mul_pos hC (sub_pos.mpr hLpow1)
  obtain ⟨Rbuf, hRbuf, hRsmall⟩ :=
    exists_nonneg_buffer_exp_defect_lt
      (K := (-p.χ) * M ^ p.m * M ^ p.γ) hbudget
  have hdefectSmall :
      (-p.χ) * M ^ p.m *
          (Real.exp (-Rbuf) / 2 * M ^ p.γ) <
        C * (1 - L ^ p.α) := by
    calc
      (-p.χ) * M ^ p.m *
          (Real.exp (-Rbuf) / 2 * M ^ p.γ) =
          ((-p.χ) * M ^ p.m * M ^ p.γ) *
            (Real.exp (-Rbuf) / 2) := by ring
      _ < C * (1 - L ^ p.α) := hRsmall
  have hUevent : ∀ᶠ z in atBot, 1 - e / 2 < U z := by
    have hnhds : Set.Ioi (1 - e / 2) ∈ nhds (1 : ℝ) :=
      Ioi_mem_nhds (by linarith)
    exact hTW.lim_neg_inf.1 hnhds
  rcases eventually_atBot.1 hUevent with ⟨A, hUA⟩
  let x₀ : ℝ := min (A - Rbuf) Rleft
  have hx₀_left : x₀ ≤ Rleft := by
    dsimp [x₀]
    exact min_le_right _ _
  have hx₀_buf : x₀ + Rbuf ≤ A := by
    have hx : x₀ ≤ A - Rbuf := by
      dsimp [x₀]
      exact min_le_left _ _
    linarith
  obtain ⟨Tbuf, hbufferClose⟩ :=
    eventually_coMovingPath_close_on_Icc_of_weightedL2_of_spatialModulus
      heta hweighted hmod (a := x₀) (b := x₀ + Rbuf)
        (e / 2) (by positivity)
  let t₀ : ℝ := max (max Tleft Tbuf) 1
  have ht₀ : 0 < t₀ :=
    lt_of_lt_of_le zero_lt_one (le_max_right (max Tleft Tbuf) 1)
  have hTleft_t₀ : Tleft ≤ t₀ :=
    (le_max_left Tleft Tbuf).trans (le_max_left (max Tleft Tbuf) 1)
  have hTbuf_t₀ : Tbuf ≤ t₀ :=
    (le_max_right Tleft Tbuf).trans (le_max_left (max Tleft Tbuf) 1)
  let q : ℝ → ℝ → ℝ := fun s x =>
    wholeLineCauchyGlobalU p u₀ (t₀ + max s 0)
      (x + c * (t₀ + max s 0))
  have hqcont : Continuous (fun z : ℝ × ℝ => q z.1 z.2) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hphys : 0 < t₀ + max z.1 0 := by
      have : 0 ≤ max z.1 0 := le_max_right _ _
      linarith
    have hbase := wholeLineCauchyGlobalU_joint_hasFDerivAt_positive
      p hceiling u₀ hu₀ hphys
        (x := z.2 + c * (t₀ + max z.1 0))
    have hmap : ContinuousAt
        (fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) z := by
      fun_prop
    simpa [q, Function.comp_def] using
      hbase.continuousAt.comp
        (f := fun a : ℝ × ℝ =>
          (t₀ + max a.1 0, a.2 + c * (t₀ + max a.1 0))) hmap
  have hqrange : ∀ s, 0 ≤ s → ∀ x,
      q s x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    have hphys : 0 ≤ t₀ + s := by linarith
    constructor
    · simpa [q, max_eq_left hs] using
        wholeLineCauchyGlobal_nonnegative
          p hceiling u₀ hu₀ hphys (x + c * (t₀ + s))
    · simpa [q, M, max_eq_left hs] using
        wholeLineCauchyGlobal_le_max_one_of_chi_nonpos
          p hchi.le u₀ hu₀ ‖u₀‖
          (fun y => WholeLineBUC.apply_le_norm u₀ y) hphys
          (x + c * (t₀ + s))
  have hinit : ∀ x ∈ Set.Iic x₀, C ≤ q 0 x := by
    intro x hx
    have hdx := hleftFloor t₀ hTleft_t₀ x (hx.trans hx₀_left)
    have hCd : C ≤ d := by
      have hhalf : C ≤ d / 2 := by
        dsimp [C]
        exact min_le_left _ _
      linarith
    exact hCd.trans (by simpa [q] using hdx)
  have hbuffer : ∀ s, 0 ≤ s →
      ∀ x ∈ Set.Icc x₀ (x₀ + Rbuf), L ≤ q s x := by
    intro s hs x hx
    have htime : Tbuf ≤ t₀ + s := hTbuf_t₀.trans (by linarith)
    have hclose := hbufferClose (t₀ + s) htime x hx
    have hUlower := hUA x (hx.2.trans hx₀_buf)
    have hdiffLower : -(e / 2) <
        coMovingPath c (wholeLineCauchyGlobalU p u₀) (t₀ + s) x - U x :=
      neg_lt_of_abs_lt hclose
    have hraw : L ≤
        wholeLineCauchyGlobalU p u₀ (t₀ + s)
          (x + c * (t₀ + s)) := by
      dsimp [L]
      change -(e / 2) <
        wholeLineCauchyGlobalU p u₀ (t₀ + s)
            (x + c * (t₀ + s)) - U x at hdiffLower
      linarith
    simpa [q, max_eq_left hs] using hraw
  have htimeOp : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun r : ℝ => q r x)
        (paperWaveOperator p c (q s) (q s) x) s := by
    intro s x hs
    have hphysical : 0 < t₀ + s := by linarith
    have hraw :=
      wholeLineCauchyGlobal_coMovingRestart_hasDerivAt_paperWaveOperator
        p hceiling u₀ hu₀ c t₀ hphysical x
    have hev : (fun r : ℝ => q r x) =ᶠ[nhds s]
        fun r => wholeLineCauchyGlobalU p u₀ (t₀ + r)
          (x + c * (t₀ + r)) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      change 0 < r at hr
      simp [q, max_eq_left hr.le]
    have hcongr := hraw.congr_of_eventuallyEq hev
    simpa [q, max_eq_left hs.le] using hcongr
  have htimeq : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun r : ℝ => q r x)
        (deriv (fun r : ℝ => q r x) s) s := by
    intro s x hs
    exact (htimeOp hs).differentiableAt.hasDerivAt
  have hsliceC2 : ∀ ⦃s : ℝ⦄, 0 < s → ContDiff ℝ 2 (q s) := by
    intro s hs
    have hphysical : 0 < t₀ + s := by linarith
    simpa [q, max_eq_left hs.le] using
      wholeLineCauchyGlobal_coMovingRestart_contDiff_two
        p hceiling u₀ hu₀ c t₀ hphysical
  have hspace1q : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun y : ℝ => q s y)
        (deriv (fun y : ℝ => q s y) x) x := by
    intro s x hs
    exact ((hsliceC2 hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hspace2q : ∀ ⦃s x : ℝ⦄, 0 < s →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q s z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x) x := by
    intro s x hs
    exact (hsliceC2 hs).differentiable_deriv_two.differentiableAt.hasDerivAt
  have hpdeq : ∀ ⦃s x : ℝ⦄, 0 < s → x < x₀ →
      deriv (fun r : ℝ => q r x) s =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x +
          c * deriv (fun y : ℝ => q s y) x -
          p.χ *
            (p.m * (q s x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q s y) x *
                deriv (frozenElliptic p (q s)) x +
              (q s x) ^ p.m *
                (frozenElliptic p (q s) x - (q s x) ^ p.γ)) +
          reactionFun p.α (q s x) := by
    intro s x hs _hx
    have hphysical : 0 < t₀ + s := by linarith
    have hqx : 0 < q s x := by
      simpa [q, max_eq_left hs.le] using
        wholeLineCauchyGlobal_pos_of_posAtBot
          p hceiling u₀ hu₀ hleft hphysical
            (x + c * (t₀ + s))
    have hiter : iteratedDeriv 2 (q s) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q s z) y) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    calc
      deriv (fun r : ℝ => q r x) s =
          paperWaveOperator p c (q s) (q s) x := (htimeOp hs).deriv
      _ = iteratedDeriv 2 (q s) x + c * deriv (q s) x -
            p.χ *
              (p.m * (q s x) ^ (p.m - 1) * deriv (q s) x *
                  deriv (frozenElliptic p (q s)) x +
                (q s x) ^ p.m *
                  (frozenElliptic p (q s) x - (q s x) ^ p.γ)) +
            reactionFun p.α (q s x) :=
          paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p hqx
      _ = _ := by rw [hiter]
  obtain ⟨S, hS0, hfloor⟩ := eventually_leftHalfLine_ge_of_buffered_chiNegKPP
    p hchi.le hRbuf hM hC hCL hL1 hLM hL₀L hdefectSmall hqcont
      hqrange hinit hbuffer htimeq hspace1q hspace2q hpdeq
  obtain ⟨Tup, hupper⟩ := eventually_atTop.1
    (wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
      p hchi.le u₀ hu₀ e he)
  refine ⟨max 0 (-x₀), max (t₀ + S) Tup, ?_⟩
  intro t z ht hz
  have htKPP : S ≤ t - t₀ := by
    have := (le_max_left (t₀ + S) Tup).trans ht
    linarith
  have hrel0 : 0 ≤ t - t₀ := by
    have := (le_max_left (t₀ + S) Tup).trans ht
    linarith
  have hcut : -max 0 (-x₀) ≤ x₀ := by
    simpa using neg_le_neg (le_max_right (0 : ℝ) (-x₀))
  have hlower := hfloor (t - t₀) htKPP z
    (Set.mem_Iic.mpr (hz.trans hcut))
  have huLower : 1 - 2 * e <
      wholeLineCauchyGlobalU p u₀ t (z + c * t) := by
    simpa [q, L₀, max_eq_left hrel0, coMovingPath] using hlower
  have htUpper : Tup ≤ t := (le_max_right (t₀ + S) Tup).trans ht
  have huUpper := hupper t htUpper (z + c * t)
  have habs :
      |wholeLineCauchyGlobalU p u₀ t (z + c * t) - 1| < epsilon := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [coMovingPath] using habs
