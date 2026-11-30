-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_finiteband_count_moments_occupancy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:04:37.353155+00:00
-- url     : https://prove2.me/submissions/da76fe2e-0b1e-4850-b79b-cccf13c55b11

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_f6.hex_33.Thm_AvramDividend_Classical_avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard
import Theorems.hex_d9.hex_c5.Thm_AvramDividend_Classical_avram_p2_f_weighted_original_intrinsic_rectangle_measurable
import Theorems.hex_0d.hex_44.Thm_AvramDividend_Classical_avram_ja34_original_all_negative_borel_expected_count_exact
import Theorems.hex_3a.hex_5c.Thm_AvramDividend_Classical_avram_p2_e_compensator_finite_nu_count_ae_finite
import Theorems.hex_81.hex_46.Thm_AvramDividend_Classical_avram_p2_e_compensator_intrinsic_rectangle_count_measurable
import Theorems.hex_e5.hex_b8.Thm_AvramDividend_Classical_avram_a25_prob_twojump_le_half_second_factorial_mean_20261115
import Theorems.hex_0a.hex_13.Thm_AvramDividend_Classical_avram_p4_f2_original_band_count_factorial_moment_exact
import Theorems.hex_90.hex_19.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_negative_band_rate_finite_n
import Theorems.hex_0a.hex_ab.Thm_AvramDividend_Classical_avram_a127_integer_count_nonvoid_probability_first_second_factorial_moment_bounds_20261114
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Nat
noncomputable section

private theorem a07_nat_count
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    ∃ K : Ω → ℕ,
      Measurable K ∧
      ∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  change ∃ K : Ω → ℕ, Measurable K ∧
      ∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal
  let K : Ω → ℕ := fun ω => Nat.floor (N ω).toReal
  have hMeas : Measurable N := by
    simpa only [N, zero_add] using
      (avram_p2_f_weighted_original_intrinsic_rectangle_measurable X 0 T B hB)
  have hFin : ∀ᵐ ω ∂P, N ω < ⊤ := by
    apply avram_p2_e_compensator_finite_nu_count_ae_finite
      X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB hν
    simpa only [tsub_zero, N] using
      (avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg)
  refine ⟨K, hMeas.ennreal_toReal.nat_floor, ?_⟩
  filter_upwards [hFin] with ω hω
  let S : Set ℝ≥0 := {u : ℝ≥0 |
    0 < u ∧ (0 : ℝ≥0) < u ∧ u ≤ T ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}
  have hCount : N ω = (S.encard : ℝ≥0∞) := by
    simpa only [N, S] using
      (avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard X ω 0 T B hB)
  have hSetFin : S.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hE : (S.encard : ℝ≥0∞) < ⊤ := by
      simpa only [hCount] using hω
    exact_mod_cast hE
  obtain ⟨n, hn⟩ := hSetFin.exists_encard_eq_coe
  have hN : N ω = (n : ℝ≥0∞) := by
    rw [hCount, hn]
    simp
  change ((Nat.floor (N ω).toReal : ℕ) : ℝ) = (N ω).toReal
  rw [hN]
  simp only [ENNReal.toReal_natCast, Nat.floor_natCast]

private theorem a07_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    Integrable (fun ω => (N ω).toReal) P ∧
      (∫ ω, (N ω).toReal ∂P) =
        ((T : ℝ≥0∞) * X.ν B).toReal := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  change Integrable (fun ω => (N ω).toReal) P ∧
    (∫ ω, (N ω).toReal ∂P) =
      ((T : ℝ≥0∞) * X.ν B).toReal
  have hMeas : Measurable N :=
    avram_p2_e_compensator_intrinsic_rectangle_count_measurable
      X 0 T zero_le B hB
  have hRate : (∫⁻ ω, N ω ∂P) =
      (T : ℝ≥0∞) * X.ν B := by
    simpa [N] using avram_ja34_original_all_negative_borel_expected_count_exact
      X T B hB hNeg
  have hNu : X.ν B ≠ ⊤ := ne_of_lt hν
  have hRateFin : ((T : ℝ≥0∞) * X.ν B) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hNu
  have hLin : (∫⁻ ω, N ω ∂P) ≠ ⊤ := by
    rw [hRate]
    exact hRateFin
  have hInt : Integrable (fun ω => (N ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hLin
  have hAe : ∀ᵐ ω ∂P, N ω < ⊤ := ae_lt_top hMeas hLin
  have hRealMean :
      (∫ ω, (N ω).toReal ∂P) = (∫⁻ ω, N ω ∂P).toReal :=
    integral_toReal hMeas.aemeasurable hAe
  exact ⟨hInt, hRealMean.trans (congrArg ENNReal.toReal hRate)⟩

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) (hν : X.ν B < ⊤) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    let r : ℝ := ((T : ℝ≥0∞) * X.ν B).toReal
    let R : ℝ := ((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((j : ℝ) + 1))))).toReal
    ∃ K : Ω → ℕ, Measurable K ∧
      (∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞)) ∧
      (r - R ^ 2 ≤ 1 - (P {ω | N ω = 0}).toReal ∧
        1 - (P {ω | N ω = 0}).toReal ≤ r) ∧
      (P {ω | (2 : ℝ) ≤ (N ω).toReal}).toReal ≤ R ^ 2 / 2 := by
  intro N r R
  let : IsProbabilityMeasure P := X.isProbability
  let C : Set ℝ := Iic (-(1 / ((j : ℝ) + 1)))
  let M : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc 0 T ×ˢ C)
  have hC : MeasurableSet C := measurableSet_Iic
  have hCN : C ⊆ Iio (0 : ℝ) := fun y hy =>
    lt_of_le_of_lt (show y ≤ -(1 / ((j : ℝ) + 1)) from hy)
      (neg_lt_zero.mpr (by positivity))
  have hNeg : B ⊆ Iio (0 : ℝ) := hSep.trans hCN
  have hCν : X.ν C < ⊤ :=
    avram_p2_e_compensator_original_negative_band_rate_finite_n X j
  obtain ⟨K,hK,hEq⟩ := a07_nat_count X T B hB hNeg hν
  obtain ⟨J,hJ,hJEq⟩ := a07_nat_count X T C hC hCN hCν
  have hm : Measurable N := avram_p2_e_compensator_intrinsic_rectangle_count_measurable
    X 0 T zero_le B hB
  have hMm : Measurable M := avram_p2_e_compensator_intrinsic_rectangle_count_measurable
    X 0 T zero_le C hC
  have hRate : (∫⁻ ω, N ω ∂P) = (T : ℝ≥0∞) * X.ν B := by
    simpa [N] using avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg
  have hRateM : (∫⁻ ω, M ω ∂P) = (T : ℝ≥0∞) * X.ν C := by
    simpa [M] using avram_ja34_original_all_negative_borel_expected_count_exact X T C hC hCN
  have hLin : (∫⁻ ω, N ω ∂P) ≠ ⊤ := by
    rw [hRate]
    exact ENNReal.mul_ne_top (by simp) (ne_of_lt hν)
  have hLinM : (∫⁻ ω, M ω ∂P) ≠ ⊤ := by
    rw [hRateM]
    exact ENNReal.mul_ne_top (by simp) (ne_of_lt hCν)
  have hFin := ae_lt_top hm hLin
  have hFinM := ae_lt_top hMm hLinM
  have hCast : ∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞) := by
    filter_upwards [hFin,hEq] with ω hf he
    calc
      N ω = ENNReal.ofReal (N ω).toReal := (ENNReal.ofReal_toReal (ne_of_lt hf)).symm
      _ = (K ω : ℝ≥0∞) := by rw [← he]; simp
  have hFact := avram_p4_f2_original_band_count_factorial_moment_exact X T j
  have hF : Integrable (fun ω => (M ω).toReal * ((M ω).toReal-1)) P ∧
      (∫ ω, (M ω).toReal * ((M ω).toReal-1) ∂P) = R^2 := hFact
  have hPoly : ∀ᵐ ω ∂P, (K ω : ℝ) * ((K ω : ℝ)-1) ≤
      (M ω).toReal * ((M ω).toReal-1) := by
    filter_upwards [hEq,hJEq,hFinM] with ω he hj hf
    have hle : N ω ≤ M ω := measure_mono (Set.prod_mono Subset.rfl hSep)
    have hle' : (K ω : ℝ) ≤ (J ω : ℝ) := by
      rw [he,hj]
      exact ENNReal.toReal_mono (ne_of_lt hf) hle
    have hK0 : 0 ≤ (K ω : ℝ) := by positivity
    have hJ0 : 0 ≤ (J ω : ℝ) := by positivity
    rw [← hj]
    by_cases hk : K ω = 0
    · simp [hk]
      by_cases hj0 : J ω = 0
      · simp [hj0]
      · have hj1 : (1 : ℝ) ≤ J ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
        exact mul_nonneg hJ0 (sub_nonneg.mpr hj1)
    · have hk1 : (1 : ℝ) ≤ K ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      exact mul_le_mul hle' (sub_le_sub_right hle' 1) (sub_nonneg.mpr hk1) hJ0
  have hNonneg (ω : Ω) : 0 ≤ (K ω : ℝ) * ((K ω : ℝ)-1) := by
    by_cases hk : K ω = 0
    · simp [hk]
    · have h : (1 : ℝ) ≤ K ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hMeas : Measurable (fun ω => (K ω : ℝ) * ((K ω : ℝ)-1)) := by
    fun_prop
  have hiFact : Integrable (fun ω => (K ω : ℝ) * ((K ω : ℝ)-1)) P :=
    hF.1.mono' hMeas.aestronglyMeasurable (by
      filter_upwards [hPoly] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hNonneg ω)] using hω)
  have hFactBound : (∫ ω, (K ω : ℝ) * ((K ω : ℝ)-1) ∂P) ≤ R^2 :=
    (integral_mono_ae hiFact hF.1 hPoly).trans_eq hF.2
  have hFirst := a07_mean X T B hB hNeg hν
  have hi : Integrable (fun ω => (K ω : ℝ)) P := hFirst.1.congr (by filter_upwards [hEq] with ω he; exact he.symm)
  have hMean : (∫ ω, (K ω : ℝ) ∂P) = r :=
    (integral_congr_ae hEq).trans hFirst.2
  have hpoly : (fun ω => (K ω : ℝ)^2) =
      (fun ω => (K ω : ℝ)*((K ω : ℝ)-1)+(K ω : ℝ)) := by
    funext ω
    ring
  have hs : Integrable (fun ω => (K ω : ℝ)^2) P := by
    rw [hpoly]
    exact hiFact.add hi
  have hSecond : (∫ ω, (K ω : ℝ)^2 ∂P) ≤ R^2+r := by
    rw [hpoly, integral_add hiFact hi,hMean]
    exact add_le_add_left hFactBound _
  have hVoid : {ω | N ω = 0} =ᵐ[P] {ω | K ω = 0} := by
    filter_upwards [hCast] with ω he
    apply propext
    change (N ω = 0) ↔ K ω = 0
    rw [he]
    simp
  have hBounds := avram_a127_integer_count_nonvoid_probability_first_second_factorial_moment_bounds_20261114
    K hK hi hs
  dsimp only at hBounds
  rw [hMean] at hBounds
  refine ⟨K,hK,hCast,?_,?_⟩
  · rw [measure_congr hVoid]
    constructor <;> linarith [hBounds.1,hBounds.2,hSecond]
  · have hEvt : {ω : Ω | 2 ≤ K ω} =ᵐ[P] {ω | (2 : ℝ) ≤ (N ω).toReal} := by
      filter_upwards [hEq] with ω he
      apply propext
      change 2 ≤ K ω ↔ (2 : ℝ) ≤ (N ω).toReal
      rw [← he]
      exact_mod_cast (Iff.rfl : 2 ≤ K ω ↔ 2 ≤ K ω)
    rw [← measure_congr hEvt]
    exact (avram_a25_prob_twojump_le_half_second_factorial_mean_20261115
      P K hK hiFact).trans (by linarith)
