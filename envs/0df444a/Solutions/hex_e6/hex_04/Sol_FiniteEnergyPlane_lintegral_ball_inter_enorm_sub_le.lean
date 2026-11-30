-- Prove2me | solution 1 for FiniteEnergyPlane.lintegral_ball_inter_enorm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:32:48.515218+00:00
-- url     : https://prove2.me/submissions/39df7175-1fc1-4691-91a2-0f00125b082c

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_51.hex_63.Thm_FiniteEnergyPlane_enorm_sub_le_setLIntegral_fderiv_segment
import Theorems.hex_a8.hex_00.Thm_FiniteEnergyPlane_lintegral_comp_add_smul_sub
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem rk1c_real {p t r : ℝ} (hp : 2 < p) (ht : 0 < t) (hr : 0 < r) :
    (t ^ 2)⁻¹ * ((t * r) ^ 2 * π) ^ (1 - 1 / p) =
      (π ^ (1 - 1 / p) * r ^ (2 * (1 - 1 / p))) * t ^ (-2 / p) := by
  have hβ : (2 : ℝ) * (1 - 1 / p) - 2 = -2 / p := by
    have : p ≠ 0 := by linarith
    field_simp; ring
  rw [Real.mul_rpow (by positivity) Real.pi_pos.le, mul_pow, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_natCast r 2,
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hr.le, ← hβ, Real.rpow_sub ht]
  push_cast
  have : t ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp

theorem rk1c_real2 {p r : ℝ} (hr : 0 < r) :
    r * (π ^ (1 - 1 / p) * r ^ (2 * (1 - 1 / p))) = π ^ (1 - 1 / p) * r ^ (3 - 2 / p) := by
  have : (3 : ℝ) - 2 / p = 1 + 2 * (1 - 1 / p) := by ring
  rw [this, Real.rpow_add hr, Real.rpow_one]; ring

theorem rk1c_main (p : ℝ) (hp : 2 < p) :
    ∃ C₀ : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ r : ℝ, 0 < r →
        ∫⁻ z in ball x r ∩ ball 0 1, ‖u z - u x‖ₑ ≤
          C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) *
            eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  set β : ℝ := 1 - 1 / p with hβ
  have hβ0 : 0 ≤ β := by
    rw [hβ, sub_nonneg, div_le_one (by linarith)]; linarith
  set I : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-2 / p)) with hI
  have hI_top : I ≠ ⊤ := by
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-2 / p)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by
        rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]; linarith)
    have hon : IntegrableOn (fun t : ℝ => t ^ (-2 / p)) (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint).mono_set
        Ioo_subset_Ioc_self
    refine (lt_of_le_of_lt (lintegral_mono fun t => ?_) hon.2).ne
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine ⟨(ENNReal.ofReal (π ^ β) * I).toNNReal, ?_⟩
  intro u hu x hx r hr
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_top)]
  set N := eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
    with hN
  set E : Set (ℝ × ℂ) := {q | dist q.2 x < q.1 * r ∧ ‖q.2‖ < 1} with hE
  have hEm : MeasurableSet E :=
    ((isOpen_lt (continuous_snd.dist continuous_const)
      (continuous_fst.mul continuous_const)).inter
      (isOpen_lt continuous_snd.norm continuous_const)).measurableSet
  set Φ : ℝ × ℂ → ℝ≥0∞ := E.indicator fun q => ‖fderiv ℝ u q.2‖ₑ with hΦ
  have hΦm : Measurable Φ :=
    (((measurable_fderiv ℝ u).enorm).comp measurable_snd).indicator hEm
  set F : ℂ → ℝ → ℝ≥0∞ := fun z t => Φ (t, x + t • (z - x)) with hF
  have hFm : Measurable (Function.uncurry F) :=
    hΦm.comp (by fun_prop : Measurable fun q : ℂ × ℝ => (q.2, x + q.2 • (q.1 - x)))
  -- Step 1: the segment bound
  have h1 : ∀ z ∈ ball x r ∩ ball 0 1,
      ‖u z - u x‖ₑ ≤ ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, F z t := by
    rintro z ⟨hzx, hz⟩
    refine (enorm_sub_le_setLIntegral_fderiv_segment hu hx hz).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have hseg : (t, x + t • (z - x)) ∈ E := by
      refine ⟨?_, ?_⟩
      · show dist (x + t • (z - x)) x < t * r
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) ht.1
      · show ‖x + t • (z - x)‖ < 1
        rw [mem_closedBall_zero_iff] at hx
        rw [mem_ball_zero_iff] at hz
        have he : x + t • (z - x) = (1 - t) • x + t • z := by
          simp only [smul_sub, sub_smul, one_smul]; abel
        rw [he]
        calc ‖(1 - t) • x + t • z‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
          _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                Real.norm_of_nonneg ht.1.le]
          _ < 1 := by nlinarith [norm_nonneg x, norm_nonneg z, ht.1, ht.2]
    simp only [hF, hΦ, Set.indicator_of_mem hseg]
    rw [mul_comm (ENNReal.ofReal r)]
    refine mul_le_mul' le_rfl ?_
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (by rw [← dist_eq_norm]; exact (mem_ball.1 hzx).le)
  -- Step 2: per-t bound
  have h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ z, F z t ≤
      N * ENNReal.ofReal (π ^ β * r ^ (2 * β)) * ENNReal.ofReal (t ^ (-2 / p)) := by
    intro t ht
    have hB := lintegral_comp_add_smul_sub (fun w => Φ (t, w))
      (hΦm.comp measurable_prodMk_left) x ht.1
    simp only [hF]
    rw [hB]
    set Et : Set ℂ := ball x (t * r) ∩ ball 0 1 with hEt
    have hEt_m : MeasurableSet Et := measurableSet_ball.inter measurableSet_ball
    have hind : (fun w => Φ (t, w)) = Et.indicator fun w => ‖fderiv ℝ u w‖ₑ := by
      funext w
      by_cases hw : w ∈ Et
      · have : (t, w) ∈ E := ⟨mem_ball.1 hw.1, mem_ball_zero_iff.1 hw.2⟩
        simp [hΦ, Set.indicator_of_mem this, Set.indicator_of_mem hw]
      · have : (t, w) ∉ E := fun h => hw ⟨mem_ball.2 h.1, mem_ball_zero_iff.2 h.2⟩
        simp [hΦ, Set.indicator_of_notMem this, Set.indicator_of_notMem hw]
    rw [hind, lintegral_indicator hEt_m]
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
    have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1
      (μ := volume.restrict Et) ((measurable_fderiv ℝ u).aestronglyMeasurable)
    rw [eLpNorm_one_eq_lintegral_enorm] at hH
    have hmono : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict Et) ≤ N :=
      eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
    have hvol : (volume.restrict Et) univ ^ (1 / (1 : ℝ≥0∞).toReal -
        1 / (ENNReal.ofReal p).toReal) ≤ ENNReal.ofReal (((t * r) ^ 2 * π) ^ β) := by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), div_one,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg (t * r)) Real.pi_pos.le) hβ0]
      refine ENNReal.rpow_le_rpow ((measure_mono inter_subset_left).trans ?_) hβ0
      rw [Complex.volume_ball, ENNReal.ofReal_mul (p := (t * r) ^ 2) (sq_nonneg _),
        ENNReal.ofReal_pow (mul_pos ht.1 hr).le, ← NNReal.coe_real_pi,
        ENNReal.ofReal_coe_nnreal]
    calc ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ w in Et, ‖fderiv ℝ u w‖ₑ
        ≤ ENNReal.ofReal (t ^ 2)⁻¹ * (N * ENNReal.ofReal (((t * r) ^ 2 * π) ^ β)) :=
          mul_le_mul' le_rfl (hH.trans (mul_le_mul' hmono hvol))
      _ = N * ENNReal.ofReal ((t ^ 2)⁻¹ * ((t * r) ^ 2 * π) ^ β) := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ = N * ENNReal.ofReal (π ^ β * r ^ (2 * β)) * ENNReal.ofReal (t ^ (-2 / p)) := by
          rw [hβ, rk1c_real hp ht.1 hr, ENNReal.ofReal_mul (by positivity), mul_assoc]
  -- Step 3: assemble
  calc ∫⁻ z in ball x r ∩ ball 0 1, ‖u z - u x‖ₑ
      ≤ ∫⁻ z in ball x r ∩ ball 0 1, ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, F z t :=
        setLIntegral_mono' (measurableSet_ball.inter measurableSet_ball) h1
    _ ≤ ∫⁻ z, ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, F z t := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z, F z t := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ ENNReal.ofReal r * ∫⁻ t in Ioo (0 : ℝ) 1,
          N * ENNReal.ofReal (π ^ β * r ^ (2 * β)) * ENNReal.ofReal (t ^ (-2 / p)) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo h2)
    _ = ENNReal.ofReal r * (N * ENNReal.ofReal (π ^ β * r ^ (2 * β)) * I) := by
        rw [lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (π ^ β) * I * ENNReal.ofReal (r ^ (3 - 2 / p)) * N := by
        have h := rk1c_real2 (p := p) hr
        rw [← hβ] at h
        have : ENNReal.ofReal r * ENNReal.ofReal (π ^ β * r ^ (2 * β)) =
            ENNReal.ofReal (π ^ β) * ENNReal.ofReal (r ^ (3 - 2 / p)) := by
          rw [← ENNReal.ofReal_mul hr.le, h, ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal r * (N * ENNReal.ofReal (π ^ β * r ^ (2 * β)) * I)
            = (ENNReal.ofReal r * ENNReal.ofReal (π ^ β * r ^ (2 * β))) * N * I := by ring
          _ = _ := by rw [this]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (p : ℝ) (hp : 2 < p) :
    ∃ C₀ : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ r : ℝ, 0 < r →
        ∫⁻ z in ball x r ∩ ball 0 1, ‖u z - u x‖ₑ ≤
          C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) *
            eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
  rk1c_main p hp
