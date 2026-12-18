-- Prove2me | solution 1 for MultiunitProphetEVT.prophet_layer_cake
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:30.563664+00:00
-- url     : https://prove2.me/submissions/dd430fd8-7c11-4165-b2c0-7a9b156e3f3f

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Theorems.hex_3a.hex_55.Thm_MultiunitProphetEVT_binomial_count_pi

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A size-`k` set maximizing the coordinate sum dominates its complement. -/
private lemma exists_top_set {n : ℕ} (k : ℕ) (hkn : k ≤ n) (x : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = k ∧ (∀ i ∈ S, ∀ j ∉ S, x j ≤ x i) ∧
      ∀ T : Finset (Fin n), T.card = k → ∑ i ∈ T, x i ≤ ∑ i ∈ S, x i := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.powersetCard k Finset.univ)
    (fun S => ∑ i ∈ S, x i) (Finset.powersetCard_nonempty.mpr (by simp [hkn]))
  rw [Finset.mem_powersetCard] at hS
  refine ⟨S, hS.2, ?_, fun T hT => hmax T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)⟩
  intro i hi j hj
  by_contra h
  push Not at h
  have hjS : j ∉ S.erase i := fun h' => hj (Finset.mem_of_mem_erase h')
  have hcard : (insert j (S.erase i)).card = k := by
    rw [Finset.card_insert_of_notMem hjS, Finset.card_erase_of_mem hi, hS.2]
    have : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hT := hmax (insert j (S.erase i))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
  rw [Finset.sum_insert hjS, Finset.sum_erase_eq_sub hi] at hT
  linarith

/-- On a dominating set, the number of coordinates above `u` is `min(k, N(u))`. -/
private lemma count_top {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (S : Finset (Fin n)) (hSk : S.card = k)
    (hdom : ∀ i ∈ S, ∀ j ∉ S, x j ≤ x i) (u : ℝ) :
    (S.filter (fun i => u < x i)).card =
      min k (Finset.univ.filter (fun i => u < x i)).card := by
  classical
  by_cases h : ∀ i ∈ S, u < x i
  · have h1 : S.filter (fun i => u < x i) = S := Finset.filter_true_of_mem h
    have h2 : S ⊆ Finset.univ.filter (fun i => u < x i) := fun i hi => by simp [h i hi]
    rw [h1, hSk, min_eq_left (hSk ▸ Finset.card_le_card h2)]
  · push Not at h
    obtain ⟨i0, hi0, hu⟩ := h
    have h3 : Finset.univ.filter (fun i => u < x i) = S.filter (fun i => u < x i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨?_, hj⟩
        by_contra hjS
        have := hdom i0 hi0 j hjS
        linarith
      · exact fun h => h.2
    rw [h3, min_eq_right]
    rw [← hSk]; exact Finset.card_filter_le _ _

private lemma topK_eq_sum {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (S : Finset (Fin n)) (hSk : S.card = k)
    (hmax : ∀ T : Finset (Fin n), T.card = k → ∑ i ∈ T, x i ≤ ∑ i ∈ S, x i) :
    topKSum k x = ∑ i ∈ S, x i := by
  unfold topKSum
  have : Nonempty {S : Finset (Fin n) // S.card = k} := ⟨⟨S, hSk⟩⟩
  apply le_antisymm
  · exact ciSup_le (fun T => hmax T.1 T.2)
  · exact le_ciSup (f := fun T : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ T.1, x i)
      (Set.finite_range _).bddAbove ⟨S, hSk⟩

private lemma topK_eq_lintegral {n : ℕ} (k : ℕ) (hkn : k ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ topKSum k x ∧ ENNReal.ofReal (topKSum k x) =
      ∫⁻ u in Ioi 0, ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨S, hSk, hdom, hmax⟩ := exists_top_set k hkn x
  rw [topK_eq_sum k x S hSk hmax]
  refine ⟨Finset.sum_nonneg (fun i _ => hx i), ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hx i)]
  have hpt : ∀ u : ℝ, ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ≥0∞) =
      ∑ i ∈ S, (Iio (x i)).indicator 1 u := by
    intro u
    rw [← count_top k x S hSk hdom u, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : u < x i <;> simp [h, Set.indicator]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun i _ => (measurable_one.indicator measurableSet_Iio))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (n k : ℕ) (hkn : k ≤ n) :
    prophetVal μ n k = ∫ u in Ioi 0, ∑ m ∈ Finset.range (n + 1),
      ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * tailF μ u ^ m * (1 - tailF μ u) ^ (n - m) := by
  classical
  set P := Measure.pi fun _ : Fin n => μ with hP
  have hae : ∀ᵐ x ∂P, ∀ i, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hset : {a : Fin n → ℝ | ¬ 0 ≤ a i} = Function.eval i ⁻¹' Iio 0 := by ext; simp
    rw [hset, (measurePreserving_eval (fun _ : Fin n => μ) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet, hμ]
  have hmeasT : Measurable (fun x : Fin n → ℝ => topKSum k x) := by
    unfold topKSum
    exact Measurable.iSup (fun T => Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have htail : ∀ u : ℝ, μ.real (Ioi u) = tailF μ u := by
    intro u
    unfold tailF
    rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  have ht01 : ∀ u : ℝ, 0 ≤ tailF μ u ∧ tailF μ u ≤ 1 := by
    intro u
    rw [← htail u]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun u => ∑ m ∈ Finset.range (n + 1),
      ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * tailF μ u ^ m * (1 - tailF μ u) ^ (n - m) :=
    ⟨_, rfl⟩
  rw [← hG]
  have hG0 : ∀ u, 0 ≤ G u := by
    intro u
    rw [hG]
    refine Finset.sum_nonneg (fun m _ => ?_)
    have := ht01 u
    have h1 : 0 ≤ 1 - tailF μ u := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg this.1 _)) (pow_nonneg h1 _)
  have hGm : Measurable G := by
    have hmt : Measurable (tailF μ) := by
      have : Antitone (tailF μ) := fun a b hab => by
        unfold tailF; linarith [(cdf μ).mono hab]
      exact this.measurable
    rw [hG]
    refine Finset.measurable_sum _ (fun m _ => ?_)
    exact ((measurable_const.mul measurable_const).mul (hmt.pow_const m)).mul
      ((measurable_const.sub hmt).pow_const _)
  have hN : ∀ u, ∫ x, ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ) ∂P = G u := by
    intro u
    have h := binomial_count_pi μ n (Ioi u) measurableSet_Ioi (fun m => ((min k m : ℕ) : ℝ))
    rw [htail u] at h
    rw [hG]
    convert h using 4 with x
    congr 2
  have hcard : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      (Finset.univ.filter (fun i => p.2 < p.1 i)).card) := by
    have : (fun p : (Fin n → ℝ) × ℝ => (Finset.univ.filter (fun i => p.2 < p.1 i)).card) =
        fun p => ∑ i : Fin n, if p.2 < p.1 i then 1 else 0 := by
      ext p; rw [Finset.card_filter]
    rw [this]
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const
  have hFm : Measurable (Function.uncurry fun (x : Fin n → ℝ) (u : ℝ) =>
      ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ≥0∞)) :=
    (measurable_from_nat (f := fun m : ℕ => ((min k m : ℕ) : ℝ≥0∞))).comp hcard
  unfold prophetVal
  rw [← hP]
  rw [integral_eq_lintegral_of_nonneg_ae (hae.mono fun x hx => (topK_eq_lintegral k hkn x hx).1)
      hmeasT.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0) hGm.aestronglyMeasurable]
  congr 1
  calc ∫⁻ x, ENNReal.ofReal (topKSum k x) ∂P
      = ∫⁻ x, (∫⁻ u in Ioi 0, ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ≥0∞))
          ∂P :=
        lintegral_congr_ae (hae.mono fun x hx => (topK_eq_lintegral k hkn x hx).2)
    _ = ∫⁻ u in Ioi 0, ∫⁻ x : Fin n → ℝ, ((min k (Finset.univ.filter (fun i => u < x i)).card : ℕ) : ℝ≥0∞)
          ∂P := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ u in Ioi 0, ENNReal.ofReal (G u) := by
        refine lintegral_congr (fun u => ?_)
        rw [← hN u, ofReal_integral_eq_lintegral_ofReal]
        · refine lintegral_congr (fun x => ?_)
          exact (ENNReal.ofReal_natCast _).symm
        · refine Integrable.of_bound (C := (k : ℝ)) ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact ((measurable_from_nat (f := fun m : ℕ => ((min k m : ℕ) : ℝ))).comp
              (hcard.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast min_le_left _ _
        · exact Filter.Eventually.of_forall fun x => Nat.cast_nonneg _
