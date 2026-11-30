-- Prove2me | solution 1 for FoundationsRL.LSVI.run_reward_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:54.28128+00:00
-- url     : https://prove2.me/submissions/ad8f4ea8-5e68-42a2-bd93-24b48ff055d0

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory Filter Topology

lemma RF_meas_comp {Ω S β : Type*} [Countable S] [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    (X : Ω → S) (F : S → Ω → β) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hF : ∀ x, Measurable (F x)) : Measurable (fun ω => F (X ω) ω) := by
  intro B hB
  have : (fun ω => F (X ω) ω) ⁻¹' B = ⋃ x, {ω | X ω = x} ∩ (F x) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨x, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun x => (hX x).inter (hF x hB)

lemma RF_meas_tsum {Ω S : Type*} [Countable S] [mΩ : MeasurableSpace Ω]
    (f : S → Ω → ℝ) (hf : ∀ x, Measurable (f x)) (hs : ∀ ω, Summable (fun x => f x ω)) :
    Measurable (fun ω => ∑' x, f x ω) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset S))
    (f := fun s ω => ∑ x ∈ s, f x ω) (fun s => Finset.measurable_sum s (fun x _ => hf x)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (hs ω).hasSum

lemma RF_bdd_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hC)

lemma RF_law_integral {Ω : Type*} (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hG : G ≤ m0) (A : Set Ω) (hA : MeasurableSet A) (q : Ω → ℝ)
    (hlaw : μ[A.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] q)
    (Y : Ω → ℝ) (hY : Measurable[G] Y) (C : ℝ) (hYC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Y ω * q ω ∂μ := by
  have hYm : Measurable Y := hY.mono hG le_rfl
  have hind : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hprod : Integrable (Y * A.indicator (fun _ => (1 : ℝ))) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul (measurable_const.indicator hA)) C ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only [Pi.mul_apply, Set.indicator]
    split_ifs <;> simp [hYC ω, le_trans (abs_nonneg _) (hYC ω)]
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := G) (μ := μ) hY.stronglyMeasurable hprod hind
  calc ∫ ω, Y ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ
      = ∫ ω, (μ[Y * A.indicator (fun _ => (1 : ℝ)) | G]) ω ∂μ := (integral_condExp hG).symm
    _ = ∫ ω, Y ω * (μ[A.indicator (fun _ => (1 : ℝ)) | G]) ω ∂μ := integral_congr_ae h1
    _ = ∫ ω, Y ω * q ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hlaw] with ω hω
        rw [hω]

lemma RF_disc {Ω S : Type*} [Countable S] (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hG : G ≤ m0)
    (X : Ω → S) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (p : S → Ω → ℝ) (hp0 : ∀ x ω, 0 ≤ p x ω) (hps : ∀ ω, Summable (fun x => p x ω))
    (hp1 : ∀ ω, ∑' x, p x ω ≤ 1) (hpm : ∀ x, Measurable (p x))
    (hlaw : ∀ x, μ[{ω | X ω = x}.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] p x)
    (F : S → Ω → ℝ) (hF : ∀ x, Measurable[G] (F x)) (C : ℝ) (hC : 0 ≤ C)
    (hFC : ∀ x ω, |F x ω| ≤ C) :
    ∫ ω, F (X ω) ω ∂μ = ∫ ω, ∑' x, p x ω * F x ω ∂μ := by
  have hFm : ∀ x, Measurable (F x) := fun x => (hF x).mono hG le_rfl
  have hL : (fun ω => F (X ω) ω) =
      fun ω => ∑' x, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω := by
    funext ω
    rw [tsum_eq_single (X ω)]
    · simp [Set.indicator]
    · intro x hx
      have : X ω ≠ x := Ne.symm hx
      simp [Set.indicator, this]
  have hmeas1 : ∀ x, Measurable (fun ω => F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω) :=
    fun x => (hFm x).mul (measurable_const.indicator (hX x))
  have step1 : ∫ ω, F (X ω) ω ∂μ =
      ∑' x, ∫ ω, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω ∂μ := by
    rw [hL]
    apply integral_tsum
    · intro x; exact (hmeas1 x).aestronglyMeasurable
    · rw [← lintegral_tsum (fun x => (hmeas1 x).enorm.aemeasurable)]
      apply ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂μ)
      · simp
      · apply lintegral_mono; intro ω
        dsimp only
        rw [tsum_eq_single (X ω)]
        · simp only [Set.indicator, Set.mem_setOf_eq, if_true, mul_one]
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hFC _ _)
        · intro x hx
          have : X ω ≠ x := Ne.symm hx
          simp [Set.indicator, this]
  have step2 : ∀ x, ∫ ω, F x ω * {ω | X ω = x}.indicator (fun _ => (1:ℝ)) ω ∂μ =
      ∫ ω, p x ω * F x ω ∂μ := by
    intro x
    rw [RF_law_integral G μ hG _ (hX x) (p x) (hlaw x) (F x) (hF x) C (hFC x)]
    congr 1; funext ω; ring
  have hmeas2 : ∀ x, Measurable (fun ω => p x ω * F x ω) := fun x => (hpm x).mul (hFm x)
  have step3 : ∫ ω, ∑' x, p x ω * F x ω ∂μ = ∑' x, ∫ ω, p x ω * F x ω ∂μ := by
    apply integral_tsum
    · intro x; exact (hmeas2 x).aestronglyMeasurable
    · rw [← lintegral_tsum (fun x => (hmeas2 x).enorm.aemeasurable)]
      apply ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂μ)
      · simp
      · apply lintegral_mono; intro ω
        dsimp only
        calc ∑' x, ‖p x ω * F x ω‖ₑ ≤ ∑' x, ENNReal.ofReal C * ENNReal.ofReal (p x ω) := by
              apply ENNReal.tsum_le_tsum; intro x
              rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_of_nonneg (hp0 x ω), mul_comm]
              exact mul_le_mul_of_nonneg_right (hFC x ω) (hp0 x ω)
          _ = ENNReal.ofReal C * ENNReal.ofReal (∑' x, p x ω) := by
              rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (hp0 · ω) (hps ω)]
          _ ≤ ENNReal.ofReal C * 1 := by
              gcongr; exact ENNReal.ofReal_le_one.2 (hp1 ω)
          _ = ENNReal.ofReal C := mul_one _
  rw [step1, step3]
  exact tsum_congr step2

lemma RF_cond_mean {Ω S : Type*} [Countable S] (G : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hG : G ≤ m0)
    (X : Ω → S) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (p : S → Ω → ℝ) (hp0 : ∀ x ω, 0 ≤ p x ω) (hps : ∀ ω, Summable (fun x => p x ω))
    (hp1 : ∀ ω, ∑' x, p x ω ≤ 1) (hpm : ∀ x, Measurable[G] (p x))
    (hlaw : ∀ x, μ[{ω | X ω = x}.indicator (fun _ => (1 : ℝ)) | G] =ᵐ[μ] p x)
    (V : S → Ω → ℝ) (hV : ∀ x, Measurable[G] (V x)) (hVb : ∀ x ω, |V x ω| ≤ 1)
    (Y : Ω → ℝ) (hY : Measurable[G] Y) (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) :
    Measurable[G] (fun ω => ∑' y, p y ω * V y ω) ∧
    ∫ ω, Y ω * (V (X ω) ω - ∑' y, p y ω * V y ω) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hYb
  set C' := max C 0 with hC'def
  have hC' : ∀ ω, |Y ω| ≤ C' := fun ω => (hC ω).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hYm : Measurable Y := hY.mono hG le_rfl
  have hpmm : ∀ x, Measurable (p x) := fun x => (hpm x).mono hG le_rfl
  have hVm : ∀ x, Measurable (V x) := fun x => (hV x).mono hG le_rfl
  have hpV : ∀ y ω, ‖p y ω * V y ω‖ ≤ p y ω := by
    intro y ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 y ω)]
    exact mul_le_of_le_one_right (hp0 y ω) (hVb y ω)
  have hsum : ∀ ω, Summable (fun y => p y ω * V y ω) := fun ω =>
    Summable.of_norm_bounded (hps ω) (fun y => hpV y ω)
  have hTm : Measurable[G] (fun ω => ∑' y, p y ω * V y ω) :=
    @RF_meas_tsum Ω S _ G (fun y ω => p y ω * V y ω) (fun y => (hpm y).mul (hV y)) hsum
  refine ⟨hTm, ?_⟩
  have hTb : ∀ ω, |∑' y, p y ω * V y ω| ≤ 1 := by
    intro ω
    rw [← Real.norm_eq_abs]
    exact (tsum_of_norm_bounded (hps ω).hasSum (fun y => hpV y ω)).trans (hp1 ω)
  have key := RF_disc G μ hG X hX p hp0 hps hp1 hpmm hlaw (fun y ω => Y ω * V y ω)
    (fun y => hY.mul (hV y)) C' hC'0 (fun y ω => by
      rw [abs_mul]
      calc |Y ω| * |V y ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hVb y ω) (abs_nonneg _) hC'0
        _ = C' := mul_one _)
  have e : ∀ ω, ∑' y, p y ω * (Y ω * V y ω) = Y ω * ∑' y, p y ω * V y ω := by
    intro ω; rw [← tsum_mul_left]; congr 1; funext y; ring
  have hVX : Measurable (fun ω => V (X ω) ω) := RF_meas_comp X V hX hVm
  have hi1 : Integrable (fun ω => Y ω * V (X ω) ω) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul hVX) C' (Filter.Eventually.of_forall fun ω => ?_)
    rw [abs_mul]
    calc |Y ω| * |V (X ω) ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hVb _ ω) (abs_nonneg _) hC'0
      _ = C' := mul_one _
  have hi2 : Integrable (fun ω => Y ω * ∑' y, p y ω * V y ω) μ := by
    refine RF_bdd_integrable μ _ (hYm.mul (hTm.mono hG le_rfl)) C'
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [abs_mul]
    calc |Y ω| * |∑' y, p y ω * V y ω| ≤ C' * 1 := mul_le_mul (hC' ω) (hTb ω) (abs_nonneg _) hC'0
      _ = C' := mul_one _
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2]
  have key' : ∫ ω, Y ω * V (X ω) ω ∂μ = ∫ ω, Y ω * ∑' y, p y ω * V y ω ∂μ := by
    rw [key]; simp_rw [e]
  rw [key', sub_self]

noncomputable def RF_g (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n + 1), ((k : ℝ) / 2 ^ n) *
    (Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)).indicator (fun _ => (1 : ℝ)) r

lemma RF_g_measurable (n : ℕ) : Measurable (RF_g n) := by
  unfold RF_g
  exact Finset.measurable_sum _ (fun k _ =>
    measurable_const.mul (measurable_const.indicator measurableSet_Ico))

lemma RF_dyadic (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : |RF_g n r - r| ≤ 1 / 2 ^ n := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨hr0, hr1⟩ := hr
  set k0 := ⌊r * 2 ^ n⌋₊ with hk0def
  have hrn : 0 ≤ r * 2 ^ n := by positivity
  have hk1 : (k0 : ℝ) ≤ r * 2 ^ n := Nat.floor_le hrn
  have hk2 : r * 2 ^ n < k0 + 1 := Nat.lt_floor_add_one _
  have hmem : ∀ k : ℕ, r ∈ Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) ↔ k = k0 := by
    intro k
    rw [Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN, hk0def, eq_comm, Nat.floor_eq_iff hrn]
  have hk0r : k0 ∈ Finset.range (2 ^ n + 1) := by
    rw [Finset.mem_range]
    have : (k0 : ℝ) ≤ (2 ^ n : ℕ) := by
      push_cast; calc (k0 : ℝ) ≤ r * 2 ^ n := hk1
        _ ≤ 1 * 2 ^ n := by gcongr
        _ = 2 ^ n := one_mul _
    exact Nat.lt_succ_of_le (by exact_mod_cast this)
  have hg : RF_g n r = (k0 : ℝ) / 2 ^ n := by
    unfold RF_g
    rw [Finset.sum_eq_single k0]
    · simp [Set.indicator, (hmem k0).2 rfl]
    · intro k _ hk
      have : r ∉ Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) := fun h => hk ((hmem k).1 h)
      simp [Set.indicator, this]
    · intro h; exact absurd hk0r h
  rw [hg, abs_sub_le_iff]
  constructor
  · rw [div_sub' (ne_of_gt hN), div_le_div_iff_of_pos_right hN]; linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]; linarith

lemma RF_mul_bound (a b A B : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA

lemma RF_abs_int_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (K : ℝ) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ K) : |∫ ω, f ω ∂μ| ≤ K := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := K)
    (by simpa [Real.norm_eq_abs] using hf)
  simpa [Real.norm_eq_abs] using this

open FoundationsRL.LSVI

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t h : ℕ) (ht : t ∈ Finset.Icc 1 T) (hh : h ∈ Finset.Icc 1 H) :
    (∀ᵐ ω ∂μ, rw t h ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x b, M.meanReward h x b ∈ Set.Icc (0 : ℝ) 1) ∧
    Measurable[𝓕 (timeIdx H t h)] (fun ω => ϕ (st t h ω) (pol t h (st t h ω) ω)) ∧
    Measurable[𝓕 (timeIdx H t h)]
      (fun ω => M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) ∧
    (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * (rw t h ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) ∂μ = 0) := by

  obtain ⟨μ', w, hfac⟩ := hM.factor
  have hmr : ∀ x b, M.meanReward h x b = inner ℝ (ϕ x b) (w h) := (hfac h hh).2.1
  have hG : 𝓕 (timeIdx H t h) ≤ ‹MeasurableSpace Ω› := 𝓕.le _
  have h0h : 𝓕 (timeIdx H t 0) ≤ 𝓕 (timeIdx H t h) := 𝓕.mono (by unfold timeIdx; omega)
  have hrwm : Measurable (rw t h) := (hrun.reward_meas t ht h hh).mono (𝓕.le _) le_rfl
  have hsupp : ∀ x b, ∀ᵐ r ∂(M.R h x b), r ∈ Set.Icc (0:ℝ) 1 := by
    intro x b
    rw [ae_iff]
    simpa [Set.compl_def] using hM.reward_mem h hh x b
  have hidint : ∀ x b, Integrable (fun r : ℝ => r) (M.R h x b) := by
    intro x b
    haveI := M.isProb_R h x b
    exact Integrable.of_bound measurable_id.aestronglyMeasurable 1
      (by filter_upwards [hsupp x b] with r hr
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2])
  have hmean01 : ∀ x b, M.meanReward h x b ∈ Set.Icc (0:ℝ) 1 := by
    intro x b
    haveI := M.isProb_R h x b
    constructor
    · exact integral_nonneg_of_ae (by filter_upwards [hsupp x b] with r hr; exact hr.1)
    · calc M.meanReward h x b = ∫ r, r ∂(M.R h x b) := rfl
        _ ≤ ∫ _r, (1:ℝ) ∂(M.R h x b) := integral_mono_ae (hidint x b) (integrable_const 1)
              (by filter_upwards [hsupp x b] with r hr; exact hr.2)
        _ = 1 := by simp
  have hfeat : Measurable[𝓕 (timeIdx H t h)] (fun ω => ϕ (st t h ω) (pol t h (st t h ω) ω)) :=
    RF_meas_comp (mΩ := 𝓕 (timeIdx H t h)) (st t h) (fun x ω => ϕ x (pol t h x ω))
      (fun x => hrun.state_meas t ht h hh x)
      (fun x => (hrun.pol_meas t ht h hh x).1.mono h0h le_rfl)
  have hmeanm : Measurable[𝓕 (timeIdx H t h)]
      (fun ω => M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) := by
    simp_rw [hmr]
    exact hfeat.inner measurable_const
  have hlawB : ∀ B : Set ℝ, MeasurableSet B → ∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y →
      ∀ C, (∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * {ω | rw t h ω ∈ B}.indicator (fun _ => (1:ℝ)) ω ∂μ =
      ∫ ω, Y ω * (M.R h (st t h ω) (pol t h (st t h ω) ω) B).toReal ∂μ :=
    fun B hB Y hY C hC => RF_law_integral (𝓕 (timeIdx H t h)) μ hG _ (hrwm hB) _
      (hrun.reward_law t ht h hh B hB) Y hY C hC
  have hκm : ∀ B : Set ℝ, MeasurableSet B → Measurable[𝓕 (timeIdx H t h)]
      (fun ω => (M.R h (st t h ω) (pol t h (st t h ω) ω) B).toReal) :=
    fun B hB => RF_meas_comp (mΩ := 𝓕 (timeIdx H t h)) (st t h)
      (fun x ω => (M.R h x (pol t h x ω) B).toReal) (fun x => hrun.state_meas t ht h hh x)
      (fun x => ((hrun.pol_meas t ht h hh x).2.2 B hB).mono h0h le_rfl)
  have hκle : ∀ ω B, (M.R h (st t h ω) (pol t h (st t h ω) ω) B).toReal ≤ 1 := by
    intro ω B
    haveI := M.isProb_R h (st t h ω) (pol t h (st t h ω) ω)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hrw01 : ∀ᵐ ω ∂μ, rw t h ω ∈ Set.Icc (0:ℝ) 1 := by
    have h1 := hlawB (Set.Icc (0:ℝ) 1)ᶜ measurableSet_Icc.compl (fun _ => 1) measurable_const 1
      (fun _ => by simp)
    have h2 : ∀ ω, (M.R h (st t h ω) (pol t h (st t h ω) ω) (Set.Icc (0:ℝ) 1)ᶜ).toReal = 0 :=
      fun ω => by rw [hM.reward_mem h hh]; simp
    simp only [one_mul, h2, integral_zero] at h1
    rw [integral_indicator_const (1:ℝ) (show MeasurableSet {ω | rw t h ω ∈ (Set.Icc (0:ℝ) 1)ᶜ} from
      hrwm measurableSet_Icc.compl)] at h1
    simp only [smul_eq_mul, mul_one] at h1
    have h3 : μ {ω | rw t h ω ∈ (Set.Icc (0:ℝ) 1)ᶜ} = 0 := (measureReal_eq_zero_iff).1 h1
    rw [ae_iff]
    simpa using h3
  refine ⟨hrw01, hmean01, hfeat, hmeanm, ?_⟩
  intro Y hY hYb
  obtain ⟨C, hC⟩ := hYb
  set C' := max C 0 with hC'def
  have hC' : ∀ ω, |Y ω| ≤ C' := fun ω => (hC ω).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hYm : Measurable Y := hY.mono hG le_rfl
  have hmeanm' : Measurable (fun ω => M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) :=
    hmeanm.mono hG le_rfl
  have hmeanb : ∀ ω, |M.meanReward h (st t h ω) (pol t h (st t h ω) ω)| ≤ 1 := by
    intro ω; have := hmean01 (st t h ω) (pol t h (st t h ω) ω)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  set Gn : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (2 ^ n + 1), ((k : ℝ) / 2 ^ n) *
    (M.R h (st t h ω) (pol t h (st t h ω) ω)
      (Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n))).toReal with hGndef
  have hGnm : ∀ n, Measurable (Gn n) := fun n => Finset.measurable_sum _
    (fun k _ => measurable_const.mul ((hκm _ measurableSet_Ico).mono hG le_rfl))
  have hswap : ∀ n, ∫ ω, Y ω * RF_g n (rw t h ω) ∂μ = ∫ ω, Y ω * Gn n ω ∂μ := by
    intro n
    have e1 : ∀ ω, Y ω * RF_g n (rw t h ω) = ∑ k ∈ Finset.range (2 ^ n + 1), ((k:ℝ) / 2 ^ n) *
        (Y ω * {ω | rw t h ω ∈ Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)}.indicator
          (fun _ => (1:ℝ)) ω) := by
      intro ω; unfold RF_g; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Set.indicator, Set.mem_setOf_eq]; ring
    have e2 : ∀ ω, Y ω * Gn n ω = ∑ k ∈ Finset.range (2 ^ n + 1), ((k:ℝ) / 2 ^ n) *
        (Y ω * (M.R h (st t h ω) (pol t h (st t h ω) ω)
          (Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n))).toReal) := by
      intro ω; simp only [hGndef]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_); ring
    simp_rw [e1, e2]
    rw [integral_finset_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul, integral_const_mul, hlawB _ measurableSet_Ico Y hY C' hC']
    · intro k _
      refine Integrable.const_mul ?_ _
      refine RF_bdd_integrable μ _ (hYm.mul ((hκm _ measurableSet_Ico).mono hG le_rfl)) (C' * 1)
        (Filter.Eventually.of_forall fun ω => RF_mul_bound _ _ _ _ (hC' ω) ?_ hC'0)
      rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hκle _ _
    · intro k _
      refine Integrable.const_mul ?_ _
      refine RF_bdd_integrable μ _ (hYm.mul (measurable_const.indicator (hrwm measurableSet_Ico)))
        (C' * 1) (Filter.Eventually.of_forall fun ω => RF_mul_bound _ _ _ _ (hC' ω) ?_ hC'0)
      simp only [Set.indicator]; split_ifs <;> simp
  have hGclose : ∀ n ω, |Gn n ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω)| ≤
      1 / 2 ^ n := by
    intro n ω
    haveI := M.isProb_R h (st t h ω) (pol t h (st t h ω) ω)
    have hGint : Gn n ω = ∫ r, RF_g n r ∂(M.R h (st t h ω) (pol t h (st t h ω) ω)) := by
      simp only [hGndef, RF_g]
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Ico]
        simp [measureReal_def]
      · intro k _; exact ((integrable_const (1:ℝ)).indicator measurableSet_Ico).const_mul _
    have hgint : Integrable (RF_g n) (M.R h (st t h ω) (pol t h (st t h ω) ω)) :=
      Integrable.of_bound (RF_g_measurable n).aestronglyMeasurable 2
        (by filter_upwards [hsupp (st t h ω) (pol t h (st t h ω) ω)] with r hr
            have h1 := RF_dyadic n r hr
            have h2 : (1:ℝ) / 2 ^ n ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
            rw [Real.norm_eq_abs]
            have : |r| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
            calc |RF_g n r| = |(RF_g n r - r) + r| := by ring_nf
              _ ≤ |RF_g n r - r| + |r| := abs_add_le _ _
              _ ≤ 2 := by linarith)
    rw [hGint, show M.meanReward h (st t h ω) (pol t h (st t h ω) ω) =
      ∫ r, r ∂(M.R h (st t h ω) (pol t h (st t h ω) ω)) from rfl,
      ← integral_sub hgint (hidint _ _)]
    exact RF_abs_int_le _ _ _ (by
      filter_upwards [hsupp (st t h ω) (pol t h (st t h ω) ω)] with r hr
      exact RF_dyadic n r hr)
  have hbound : ∀ n : ℕ, |∫ ω, Y ω * (rw t h ω - M.meanReward h (st t h ω)
      (pol t h (st t h ω) ω)) ∂μ| ≤ 2 * C' * (1 / 2 ^ n) := by
    intro n
    have hε0 : (0:ℝ) ≤ 1 / 2 ^ n := by positivity
    have hε1 : (1:ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hgm : Measurable (fun ω => RF_g n (rw t h ω)) := (RF_g_measurable n).comp hrwm
    have hb1 : ∀ᵐ ω ∂μ, |Y ω * (rw t h ω - RF_g n (rw t h ω))| ≤ C' * (1 / 2 ^ n) := by
      filter_upwards [hrw01] with ω hω
      refine RF_mul_bound _ _ _ _ (hC' ω) ?_ hC'0
      rw [abs_sub_comm]; exact RF_dyadic n _ hω
    have hb2 : ∀ ω, |Y ω * (Gn n ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω))| ≤
        C' * (1 / 2 ^ n) := fun ω => RF_mul_bound _ _ _ _ (hC' ω) (hGclose n ω) hC'0
    have hb3 : ∀ᵐ ω ∂μ, |Y ω * RF_g n (rw t h ω)| ≤ C' * 2 := by
      filter_upwards [hrw01] with ω hω
      refine RF_mul_bound _ _ _ _ (hC' ω) ?_ hC'0
      have h1 := RF_dyadic n _ hω
      have : |rw t h ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hω.1, hω.2]
      calc |RF_g n (rw t h ω)| = |(RF_g n (rw t h ω) - rw t h ω) + rw t h ω| := by ring_nf
        _ ≤ |RF_g n (rw t h ω) - rw t h ω| + |rw t h ω| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have hb4 : ∀ ω, |Y ω * Gn n ω| ≤ C' * 2 := by
      intro ω
      refine RF_mul_bound _ _ _ _ (hC' ω) ?_ hC'0
      have h1 := hGclose n ω
      have h2 := hmeanb ω
      calc |Gn n ω| = |(Gn n ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) +
            M.meanReward h (st t h ω) (pol t h (st t h ω) ω)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 := by linarith
    have hi1 : Integrable (fun ω => Y ω * (rw t h ω - RF_g n (rw t h ω))) μ :=
      RF_bdd_integrable μ _ (hYm.mul (hrwm.sub hgm)) _ hb1
    have hi2 : Integrable (fun ω => Y ω * (Gn n ω -
        M.meanReward h (st t h ω) (pol t h (st t h ω) ω))) μ :=
      RF_bdd_integrable μ _ (hYm.mul ((hGnm n).sub hmeanm')) _ (Filter.Eventually.of_forall hb2)
    have hi3 : Integrable (fun ω => Y ω * RF_g n (rw t h ω)) μ :=
      RF_bdd_integrable μ _ (hYm.mul hgm) _ hb3
    have hi4 : Integrable (fun ω => Y ω * Gn n ω) μ :=
      RF_bdd_integrable μ _ (hYm.mul (hGnm n)) _ (Filter.Eventually.of_forall hb4)
    have split : (fun ω => Y ω * (rw t h ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω))) =
        fun ω => (Y ω * (rw t h ω - RF_g n (rw t h ω)) + Y ω * (Gn n ω -
          M.meanReward h (st t h ω) (pol t h (st t h ω) ω))) +
          (Y ω * RF_g n (rw t h ω) - Y ω * Gn n ω) := by
      funext ω; ring
    have hA : Integrable (fun ω => Y ω * (rw t h ω - RF_g n (rw t h ω)) + Y ω * (Gn n ω -
        M.meanReward h (st t h ω) (pol t h (st t h ω) ω))) μ := hi1.add hi2
    have hB : Integrable (fun ω => Y ω * RF_g n (rw t h ω) - Y ω * Gn n ω) μ := hi3.sub hi4
    rw [split, integral_add hA hB, integral_add hi1 hi2,
      integral_sub hi3 hi4, hswap n, sub_self, add_zero]
    calc _ ≤ |∫ ω, Y ω * (rw t h ω - RF_g n (rw t h ω)) ∂μ| +
          |∫ ω, Y ω * (Gn n ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) ∂μ| :=
          abs_add_le _ _
      _ ≤ C' * (1 / 2 ^ n) + C' * (1 / 2 ^ n) :=
          add_le_add (RF_abs_int_le μ _ _ hb1)
            (RF_abs_int_le μ _ _ (Filter.Eventually.of_forall hb2))
      _ = 2 * C' * (1 / 2 ^ n) := by ring
  by_contra hD
  have hpos := abs_pos.2 hD
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < |∫ ω, Y ω * (rw t h ω - M.meanReward h (st t h ω)
      (pol t h (st t h ω) ω)) ∂μ| / (2 * C' + 1) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  have hb := hbound n
  rw [lt_div_iff₀ (by positivity)] at hn
  have e : (1:ℝ) / 2 ^ n = (1 / 2) ^ n := by rw [one_div_pow]
  rw [e] at hb
  have hp : (0:ℝ) ≤ (1/2) ^ n := by positivity
  nlinarith
