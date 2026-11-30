-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_error_deviation_true_margin_band_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:27.886893+00:00
-- url     : https://prove2.me/submissions/3465d4e3-11f6-4b9c-a8a5-9bb7fe5de29a

import Mathlib
import Theorems.hex_b4.hex_ef.Thm_FoundationsML_MultiClass_uniform_deviation_lipschitz_cost_family
import Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison

open MeasureTheory ProbabilityTheory Finset

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((P {x | |F j x| ≤ δ}).toReal +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
  classical
  intro Rn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  let φ1 : ℝ → ℝ := fun x => max 0 (min 1 (1 - x))
  let φ2 : ℝ → ℝ := fun x => max 0 (min 1 (-x))
  have hlip1 : ∀ x y, |φ1 x - φ1 y| ≤ |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_))
    rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  have hlip2 : ∀ x y, |φ2 x - φ2 y| ≤ |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_))
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  have h01_1 : ∀ x, φ1 x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h01_2 : ∀ x, φ2 x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdiv : ∀ (k : ℕ) (x : ℝ), x / (2⁻¹ : ℝ) ^ (k + 1) = x * 2 ^ (k + 1) := fun k x => by
    rw [inv_pow, div_inv_eq_mul]
  have hlipc : ∀ (φ : ℝ → ℝ), (∀ x y, |φ x - φ y| ≤ |x - y|) → ∀ (k : ℕ) (x y : ℝ),
      |φ (x / (2⁻¹ : ℝ) ^ (k + 1)) - φ (y / (2⁻¹ : ℝ) ^ (k + 1))| ≤ 2 ^ (k + 1) * |x - y| := by
    intro φ hφ k x y
    refine (hφ _ _).trans (le_of_eq ?_)
    rw [hdiv, hdiv, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]; ring
  -- the two uniform deviation events
  have hA := FoundationsML.MultiClass.uniform_deviation_lipschitz_cost_family P F hFm hFb
    (fun k x => 1 - φ1 (x / (2⁻¹ : ℝ) ^ (k + 1))) (fun k => 2 ^ (k + 1)) (fun k => by positivity)
    (fun k x => ⟨by linarith [(h01_1 (x / (2⁻¹ : ℝ) ^ (k + 1))).2],
      by linarith [(h01_1 (x / (2⁻¹ : ℝ) ^ (k + 1))).1]⟩)
    (fun k x y => by
      rw [show 1 - φ1 (x / (2⁻¹ : ℝ) ^ (k + 1)) - (1 - φ1 (y / (2⁻¹ : ℝ) ^ (k + 1))) =
        -(φ1 (x / (2⁻¹ : ℝ) ^ (k + 1)) - φ1 (y / (2⁻¹ : ℝ) ^ (k + 1))) by ring, abs_neg]
      exact hlipc φ1 hlip1 k x y) n hn t ht
  have hB := FoundationsML.MultiClass.uniform_deviation_lipschitz_cost_family P F hFm hFb
    (fun k x => φ2 (x / (2⁻¹ : ℝ) ^ (k + 1))) (fun k => 2 ^ (k + 1)) (fun k => by positivity)
    (fun k x => h01_2 _) (fun k x y => hlipc φ2 hlip2 k x y) n hn t ht
  -- pointwise estimates
  have hp1 : ∀ (x c δ : ℝ), 0 < c → c ≤ δ → φ1 (x / c) ≤ (if x ≤ 0 then (1 : ℝ) else 0) +
      (if |x| ≤ δ then (1 : ℝ) else 0) := by
    intro x c δ hc hcδ
    have hle : φ1 (x / c) ≤ 1 := (h01_1 _).2
    by_cases hx : x ≤ 0
    · rw [if_pos hx]; split_ifs <;> linarith
    · rw [if_neg hx]; push Not at hx
      by_cases hxc : x ≤ c
      · rw [if_pos (by rw [abs_of_pos hx]; linarith)]; linarith
      · push Not at hxc
        have : 1 < x / c := by rw [lt_div_iff₀ hc]; linarith
        have h0 : φ1 (x / c) = 0 := by
          simp only [φ1]; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
        rw [h0]; split_ifs <;> norm_num
  have hp1' : ∀ (x c : ℝ), 0 < c → (if x ≤ 0 then (1 : ℝ) else 0) ≤ φ1 (x / c) := by
    intro x c hc
    split_ifs with hx
    · have : x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hc.le
      simp only [φ1]; rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · exact (h01_1 _).1
  have hp2 : ∀ (x c δ : ℝ), 0 < c → c ≤ δ → (if x ≤ 0 then (1 : ℝ) else 0) -
      (if |x| ≤ δ then (1 : ℝ) else 0) ≤ φ2 (x / c) := by
    intro x c δ hc hcδ
    have h0 : 0 ≤ φ2 (x / c) := (h01_2 _).1
    by_cases hx : x ≤ -δ
    · have : x / c ≤ -1 := by rw [div_le_iff₀ hc]; linarith
      have h1 : φ2 (x / c) = 1 := by
        simp only [φ2]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [h1, if_pos (by linarith)]; split_ifs <;> norm_num
    · push Not at hx
      by_cases hx0 : x ≤ 0
      · rw [if_pos hx0, if_pos (by rw [abs_le]; constructor <;> linarith)]; linarith
      · rw [if_neg hx0]; split_ifs <;> linarith
  have hp2' : ∀ (x c : ℝ), 0 < c → φ2 (x / c) ≤ (if x ≤ 0 then (1 : ℝ) else 0) := by
    intro x c hc
    split_ifs with hx
    · exact (h01_2 _).2
    · push Not at hx
      have : 0 < x / c := div_pos hx hc
      simp only [φ2]; exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
  -- integrals of indicator-type functions
  have hite : ∀ (s : Set S), MeasurableSet s →
      ∫ z, (if z ∈ s then (1 : ℝ) else 0) ∂P = (P s).toReal := by
    intro s hs
    have e : (fun z => if z ∈ s then (1 : ℝ) else 0) = s.indicator 1 := by
      funext z; simp [Set.indicator_apply]
    rw [e, integral_indicator_one hs, measureReal_def]
  have hiteI : ∀ (s : Set S), MeasurableSet s → Integrable (fun z => if z ∈ s then (1 : ℝ) else 0) P := by
    intro s hs
    have e : (fun z => if z ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ => (1 : ℝ)) := by
      funext z; simp [Set.indicator_apply]
    rw [e]; exact (integrable_const 1).indicator hs
  have hcm : ∀ (φ : ℝ → ℝ), (∀ x y, |φ x - φ y| ≤ |x - y|) → Continuous φ := fun φ hφ =>
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      simpa [Real.dist_eq] using hφ x y).continuous
  -- inclusion
  have hsub : {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((P {x | |F j x| ≤ δ}).toReal +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n} ⊆
      {X : Fin n → S | ∃ j k, (∫ z, (fun k x => 1 - φ1 (x / (2⁻¹ : ℝ) ^ (k + 1))) k (F j z) ∂P) >
        (1 / (n : ℝ)) * ∑ i, (fun k x => 1 - φ1 (x / (2⁻¹ : ℝ) ^ (k + 1))) k (F j (X i)) +
          2 * (fun k : ℕ => (2 : ℝ) ^ (k + 1)) k * Rn +
          Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n} ∪
      {X : Fin n → S | ∃ j k, (∫ z, (fun k x => φ2 (x / (2⁻¹ : ℝ) ^ (k + 1))) k (F j z) ∂P) >
        (1 / (n : ℝ)) * ∑ i, (fun k x => φ2 (x / (2⁻¹ : ℝ) ^ (k + 1))) k (F j (X i)) +
          2 * (fun k : ℕ => (2 : ℝ) ^ (k + 1)) k * Rn +
          Real.sqrt (Real.log (k + 1) / n) + t / Real.sqrt n} := by
    rintro X ⟨j, hj⟩
    set a := (1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) with ha
    set p := (P {x | F j x ≤ 0}).toReal with hp
    have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 => (P {x | |F j x| ≤ δ}).toReal +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) := by
      refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
      have h2 : 0 ≤ 8 / (δ : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hRn0
      have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (δ : ℝ))) / n)
      have h1 : 0 ≤ (P {x | |F j x| ≤ δ}).toReal := ENNReal.toReal_nonneg
      linarith
    obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < |a - p| - t / Real.sqrt n by linarith)
    have hδ0 : 0 < (δ : ℝ) := δ.2.1
    have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
    obtain ⟨k, hk1, hkd, hdk, -⟩ := FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison hn
      0 0 le_rfl le_rfl (fun _ => (1 : ℝ)) antitone_const (fun _ _ => rfl) (fun i => F j (X i))
      δ hδ0 hδ1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set c : ℝ := (2⁻¹ : ℝ) ^ (k' + 1) with hcdef
    have hc : 0 < c := by positivity
    have hcδ : c ≤ δ := hkd.le
    have h2k : (2 : ℝ) ^ (k' + 1) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      have e : (2 : ℝ) ^ (k' + 1) * (2⁻¹ : ℝ) ^ (k' + 1) = 1 := by rw [← mul_pow]; norm_num
      nlinarith
    have hRk : 2 * (2 : ℝ) ^ (k' + 1) * Rn ≤ 8 / δ * Rn := by
      refine mul_le_mul_of_nonneg_right ?_ hRn0
      have : (8 : ℝ) / δ = 4 * (2 / δ) := by ring
      rw [this]; nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hδ0]
    have hk_le : (k' : ℝ) + 1 ≤ Real.logb 2 (2 / δ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
        show ((k' : ℝ) + 1) = ((k' + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact h2k
    have hlogk : Real.sqrt (Real.log ((k' : ℝ) + 1) / n) ≤
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hk_le) hn'.le)
    have hm0 : MeasurableSet {x | F j x ≤ 0} := measurableSet_le (hFm j) measurable_const
    have hmd : MeasurableSet {x | |F j x| ≤ (δ : ℝ)} :=
      measurableSet_le (hFm j).abs measurable_const
    have hint1 : Integrable (fun z => φ1 (F j z / c)) P :=
      Integrable.of_bound ((hcm φ1 hlip1).measurable.comp ((hFm j).div_const c)).aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h01_1 _).1]; exact (h01_1 _).2)
    have hint2 : Integrable (fun z => φ2 (F j z / c)) P :=
      Integrable.of_bound ((hcm φ2 hlip2).measurable.comp ((hFm j).div_const c)).aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h01_2 _).1]; exact (h01_2 _).2)
    have hsum1 : (1 / (n : ℝ)) * ∑ i, (1 - φ1 (F j (X i) / c)) =
        1 - (1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / c) := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    rcases lt_or_ge p a with hpa | hpa
    · -- empirical error too large: event A
      rw [abs_of_pos (by linarith)] at hδ
      left
      refine ⟨j, k', ?_⟩
      show (∫ z, (1 - φ1 (F j z / c)) ∂P) >
        (1 / (n : ℝ)) * ∑ i, (1 - φ1 (F j (X i) / c)) + 2 * (2 : ℝ) ^ (k' + 1) * Rn +
          Real.sqrt (Real.log (k' + 1) / n) + t / Real.sqrt n
      rw [integral_sub (integrable_const 1) hint1, hsum1]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hPn : a ≤ (1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / c) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hp1' _ _ hc) (by positivity)
      have hP : ∫ z, φ1 (F j z / c) ∂P ≤ p + (P {x | |F j x| ≤ δ}).toReal := by
        rw [hp, ← hite _ hm0, ← hite _ hmd, ← integral_add (hiteI _ hm0) (hiteI _ hmd)]
        exact integral_mono hint1 ((hiteI _ hm0).add (hiteI _ hmd)) fun z => by
          simpa only [Set.mem_ofPred_eq] using hp1 (F j z) c δ hc hcδ
      linarith
    · -- empirical error too small: event B
      rw [abs_of_nonpos (by linarith)] at hδ
      right
      refine ⟨j, k', ?_⟩
      show (∫ z, φ2 (F j z / c) ∂P) >
        (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / c) + 2 * (2 : ℝ) ^ (k' + 1) * Rn +
          Real.sqrt (Real.log (k' + 1) / n) + t / Real.sqrt n
      have hPn : (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / c) ≤ a :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hp2' _ _ hc) (by positivity)
      have hP : p - (P {x | |F j x| ≤ δ}).toReal ≤ ∫ z, φ2 (F j z / c) ∂P := by
        rw [hp, ← hite _ hm0, ← hite _ hmd, ← integral_sub (hiteI _ hm0) (hiteI _ hmd)]
        exact integral_mono ((hiteI _ hm0).sub (hiteI _ hmd)) hint2 fun z => by
          simpa only [Set.mem_ofPred_eq] using hp2 (F j z) c δ hc hcδ
      linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) + ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) :=
        add_le_add hA hB
    _ = ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
