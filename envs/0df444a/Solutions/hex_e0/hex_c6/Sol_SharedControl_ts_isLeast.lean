-- Prove2me | solution 1 for SharedControl.ts_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:49:29.184678+00:00
-- url     : https://prove2.me/submissions/fea9c171-0381-46df-820f-1c56a2741b2f

import Mathlib
import Definitions.hex_8a.hex_df.Def_SharedControl_Model
import Definitions.hex_b6.hex_27.Def_SharedControl_Standing
import Definitions.hex_f9.hex_3d.Def_SharedControl_Feasible
import Definitions.hex_a3.hex_41.Def_SharedControl_ts

open MeasureTheory ProbabilityTheory SharedControl

private lemma measurableSet_accept {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M)
    (t : ℝ) : MeasurableSet {ω | t ≤ M.πg + M.r ω} :=
  measurableSet_le measurable_const (measurable_const.add hM.measurable_r)

private lemma measure_accept_pos {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M)
    {t : ℝ} (ht : t < M.πg + M.rh) : 0 < M.P {ω | t ≤ M.πg + M.r ω} := by
  have hε : 0 < M.πg + M.rh - t := sub_pos.mpr ht
  have hsub : {ω | M.rh - (M.πg + M.rh - t) < M.r ω} ⊆ {ω | t ≤ M.πg + M.r ω} := by
    intro ω hω
    change t ≤ M.πg + M.r ω
    change M.rh - (M.πg + M.rh - t) < M.r ω at hω
    linarith
  exact lt_of_lt_of_le (hM.rh_max_support (M.πg + M.rh - t) hε) (measure_mono hsub)

private lemma cond_integral_eq_inv_mul_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    (M : Model Ω) (s : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(M.P[|s]) = (M.P.real s)⁻¹ * ∫ ω in s, f ω ∂M.P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    Measure.real_def]

private lemma cond_integral_nonneg_iff {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hM : Standing M) {s : Set Ω} (hs : 0 < M.P s) (f : Ω → ℝ) :
    0 ≤ ∫ ω, f ω ∂(M.P[|s]) ↔ 0 ≤ ∫ ω in s, f ω ∂M.P := by
  have := hM.isProbabilityMeasure
  rw [cond_integral_eq_inv_mul_setIntegral]
  have hpos : 0 < (M.P.real s)⁻¹ := by
    rw [inv_pos, Measure.real_def]
    exact ENNReal.toReal_pos hs.ne' (measure_ne_top M.P s)
  exact mul_nonneg_iff_of_pos_left hpos

private lemma cond_integral_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hM : Standing M) {s : Set Ω} (hs : 0 < M.P s) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(M.P[|s]) = 0 ↔ ∫ ω in s, f ω ∂M.P = 0 := by
  have := hM.isProbabilityMeasure
  rw [cond_integral_eq_inv_mul_setIntegral]
  have hpos : 0 < (M.P.real s)⁻¹ := by
    rw [inv_pos, Measure.real_def]
    exact ENNReal.toReal_pos hs.ne' (measure_ne_top M.P s)
  exact mul_eq_zero_iff_left hpos.ne'

private lemma continuous_numerator {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    Continuous (fun t : ℝ => ∫ ω in {ω | t ≤ M.πg + M.r ω}, (M.πg - M.r ω + t) ∂M.P) := by
  have := hM.isProbabilityMeasure
  have heq : (fun t : ℝ => ∫ ω in {ω | t ≤ M.πg + M.r ω}, (M.πg - M.r ω + t) ∂M.P) =
      (fun t : ℝ => ∫ ω, ({ω | t ≤ M.πg + M.r ω}.indicator (fun ω => M.πg - M.r ω + t) ω) ∂M.P) := by
    ext t
    rw [integral_indicator (measurableSet_accept M hM t)]
  rw [heq, continuous_iff_continuousAt]
  intro t₀
  let F : ℝ → Ω → ℝ := fun t ω => {ω | t ≤ M.πg + M.r ω}.indicator (fun ω => M.πg - M.r ω + t) ω
  let B : ℝ := M.πg + M.rh + (|t₀| + 1)
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · refine Filter.Eventually.of_forall (fun t => ?_)
    exact (((measurable_const.sub hM.measurable_r).add measurable_const).indicator
      (measurableSet_accept M hM t)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    filter_upwards [hM.ae_mem_Icc] with ω hω
    have hr_nonneg : 0 ≤ M.r ω := le_trans hM.rl_nonneg hω.1
    have hr_le : M.r ω ≤ M.rh := hω.2
    have hnorm_inner : ‖M.πg - M.r ω + t‖ ≤ B := by
      rw [Real.norm_eq_abs]
      have h1 : |M.πg - M.r ω + t| ≤ |M.πg - M.r ω| + |t| := abs_add_le _ _
      have h2 : |M.πg - M.r ω| ≤ |M.πg| + |M.r ω| := abs_sub _ _
      have h3 : |M.πg| = M.πg := abs_of_pos hM.πg_pos
      have h4 : |M.r ω| = M.r ω := abs_of_nonneg hr_nonneg
      dsimp only [B]
      linarith
    by_cases hmem : ω ∈ {ω | t ≤ M.πg + M.r ω}
    · simp only [Set.indicator_of_mem hmem]
      exact hnorm_inner
    · simp only [Set.indicator_of_notMem hmem, norm_zero]
      dsimp only [B]
      have : 0 ≤ |t₀| := abs_nonneg t₀
      have : 0 ≤ M.rh := le_trans hM.rl_nonneg hM.rl_lt_rh.le
      linarith [hM.πg_pos]
  · have hnull : M.P {ω | M.r ω = t₀ - M.πg} = 0 := by
      have h1 : {ω | M.r ω = t₀ - M.πg} = M.r ⁻¹' {t₀ - M.πg} := rfl
      rw [h1, ← Measure.map_apply hM.measurable_r (measurableSet_singleton _)]
      have := hM.nullSingleton
      exact measure_singleton (t₀ - M.πg)
    have hae_ne : ∀ᵐ ω ∂M.P, M.r ω ≠ t₀ - M.πg := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae_ne] with ω hω
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · have hgt' : M.πg + M.r ω < t₀ := by linarith
      have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t₀ := continuousAt_const
      refine hconst.congr ?_
      filter_upwards [Ioi_mem_nhds hgt'] with t ht
      have hnot : ω ∉ {ω | t ≤ M.πg + M.r ω} := by
        change ¬ (t ≤ M.πg + M.r ω)
        linarith [Set.mem_Ioi.mp ht]
      simp [Set.indicator_of_notMem hnot]
    · have hlt' : t₀ < M.πg + M.r ω := by linarith
      have hlin : ContinuousAt (fun t : ℝ => M.πg - M.r ω + t) t₀ :=
        continuousAt_const.add continuousAt_id
      refine hlin.congr ?_
      filter_upwards [Iio_mem_nhds hlt'] with t ht
      have hmem : ω ∈ {ω | t ≤ M.πg + M.r ω} := by
        change t ≤ M.πg + M.r ω
        linarith [Set.mem_Iio.mp ht]
      simp [Set.indicator_of_mem hmem]

private lemma feasible_rh {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    Feasible M M.rh := by
  have hrh_nonneg : 0 ≤ M.rh := le_trans hM.rl_nonneg hM.rl_lt_rh.le
  have hrh_lt : M.rh < M.πg + M.rh := by linarith [hM.πg_pos]
  have hpos : 0 < M.P {ω | M.rh ≤ M.πg + M.r ω} := measure_accept_pos M hM hrh_lt
  refine ⟨hrh_nonneg, hpos, ?_⟩
  rw [cond_integral_nonneg_iff M hM hpos]
  refine integral_nonneg_of_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [hM.ae_mem_Icc] with ω hω
  show (0 : ℝ) ≤ M.πg - M.r ω + M.rh
  linarith [hω.2, hM.πg_pos]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    IsLeast {t | Feasible M t} (ts M) ∧
      (ts M = 0 ∨
        ∫ ω, (M.πg - M.r ω + ts M) ∂(M.P[|{ω | ts M ≤ M.πg + M.r ω}]) = 0) := by
  let N : ℝ → ℝ := fun t => ∫ ω in {ω | t ≤ M.πg + M.r ω}, (M.πg - M.r ω + t) ∂M.P
  have hcont : Continuous N := continuous_numerator M hM
  have hrh : Feasible M M.rh := feasible_rh M hM
  have hne : {t | Feasible M t}.Nonempty := ⟨M.rh, hrh⟩
  have hbdd : BddBelow {t | Feasible M t} := ⟨0, fun t ht => ht.1⟩
  have hts_nonneg : 0 ≤ ts M := le_csInf hne (fun t ht => ht.1)
  have hts_le_rh : ts M ≤ M.rh := csInf_le hbdd hrh
  have hts_lt : ts M < M.πg + M.rh := by linarith [hM.πg_pos]
  have hts_pos : 0 < M.P {ω | ts M ≤ M.πg + M.r ω} := measure_accept_pos M hM hts_lt
  have hN_nonneg : 0 ≤ N (ts M) := by
    by_contra hlt
    push Not at hlt
    have hnhds : ∀ᶠ t in nhds (ts M), N t < 0 :=
      hcont.continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : ts M < ts M + δ)
    have hts_le_t : ts M ≤ t := csInf_le hbdd ht_mem
    have hdist : dist t (ts M) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hNt_neg : N t < 0 := hδ hdist
    have hNt_nonneg : 0 ≤ N t := (cond_integral_nonneg_iff M hM ht_mem.2.1 _).mp ht_mem.2.2
    linarith
  have hts_feas : Feasible M (ts M) :=
    ⟨hts_nonneg, hts_pos, (cond_integral_nonneg_iff M hM hts_pos _).mpr hN_nonneg⟩
  have hisLeast : IsLeast {t | Feasible M t} (ts M) :=
    ⟨hts_feas, fun t ht => csInf_le hbdd ht⟩
  refine ⟨hisLeast, ?_⟩
  by_cases h0 : ts M = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    rw [cond_integral_eq_zero_iff M hM hts_pos]
    by_contra hN_ne
    have hN_pos : 0 < N (ts M) := lt_of_le_of_ne hN_nonneg (Ne.symm hN_ne)
    have hts_pos_val : 0 < ts M := lt_of_le_of_ne hts_nonneg (Ne.symm h0)
    have hnhds : ∀ᶠ t in nhds (ts M), 0 < N t :=
      hcont.continuousAt.eventually (Ioi_mem_nhds hN_pos)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let ε := min (ts M / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le_half : ε ≤ ts M / 2 := min_le_left _ _
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let t' := ts M - ε
    have ht'_nonneg : 0 ≤ t' := by dsimp only [t']; linarith
    have ht'_lt_ts : t' < ts M := by dsimp only [t']; linarith
    have ht'_lt : t' < M.πg + M.rh := lt_trans ht'_lt_ts hts_lt
    have ht'_pos : 0 < M.P {ω | t' ≤ M.πg + M.r ω} := measure_accept_pos M hM ht'_lt
    have hdist : dist t' (ts M) < δ := by
      rw [Real.dist_eq]
      have : t' - ts M = -ε := by dsimp only [t']; ring
      rw [this, abs_neg, abs_of_pos hε_pos]
      exact hε_lt_δ
    have hNt'_pos : 0 < N t' := hδ hdist
    have ht'_feas : Feasible M t' :=
      ⟨ht'_nonneg, ht'_pos, (cond_integral_nonneg_iff M hM ht'_pos _).mpr hNt'_pos.le⟩
    have hle : ts M ≤ t' := csInf_le hbdd ht'_feas
    linarith
