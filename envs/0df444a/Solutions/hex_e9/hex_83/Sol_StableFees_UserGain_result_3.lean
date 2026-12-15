-- Prove2me | solution 1 for StableFees.UserGain.result_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:27:20.14148+00:00
-- url     : https://prove2.me/submissions/505051aa-917f-4719-aaf7-1824aabf0dc3

import Mathlib
import Definitions.hex_3e.hex_f6.Def_StableFees_UserGain_Model
open MeasureTheory Filter

namespace StableFees.UserGain

lemma kth_iff {m : ℕ} (x : Fin m → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (t : ℝ) :
    t ≤ kthHighest x k ↔ k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card := by
  set S : Set ℝ := {t : ℝ | k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card} with hS
  have hmono : ∀ s u : ℝ, s ≤ u → u ∈ S → s ∈ S := by
    intro s u hsu hu
    simp only [hS, Set.mem_setOf_eq] at hu ⊢
    refine hu.trans (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hsu.trans hj
  have hne : S.Nonempty := by
    refine ⟨-(∑ j, |x j|), ?_⟩
    simp only [hS, Set.mem_setOf_eq]
    have : (Finset.univ.filter (fun j => -(∑ j, |x j|) ≤ x j)) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 : |x j| ≤ ∑ j, |x j| :=
        Finset.single_le_sum (f := fun j => |x j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have := neg_abs_le (x j)
      linarith
    rw [this]; simp [hkm]
  have hbdd : BddAbove S := by
    refine ⟨∑ j, |x j|, ?_⟩
    intro s hs
    simp only [hS, Set.mem_setOf_eq] at hs
    have : 0 < (Finset.univ.filter (fun j => s ≤ x j)).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.1 this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : |x j| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (f := fun j => |x j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have := le_abs_self (x j)
    linarith
  constructor
  · intro ht
    have hmem : sSup S ∈ S := by
      by_contra h
      simp only [hS, Set.mem_setOf_eq, not_le] at h
      set a := sSup S
      set F : Finset ℝ := insert (a - 1) ((Finset.univ.image x).filter (· < a)) with hF
      have hFne : F.Nonempty := ⟨a - 1, Finset.mem_insert_self _ _⟩
      set s := F.max' hFne with hs
      have hsa : s < a := by
        rw [hs, Finset.max'_lt_iff]
        intro y hy
        rw [hF, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · linarith
        · exact (Finset.mem_filter.1 hy).2
      have hxs : ∀ j, x j < a → x j ≤ s := by
        intro j hj
        apply Finset.le_max'
        rw [hF]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩)
      have hs' : (s + a) / 2 < a := by linarith
      obtain ⟨u, huS, hu⟩ := exists_lt_of_lt_csSup hne hs'
      have hm := hmono _ _ hu.le huS
      simp only [hS, Set.mem_setOf_eq] at hm
      have : (Finset.univ.filter (fun j => (s + a) / 2 ≤ x j)) ⊆ (Finset.univ.filter (fun j => a ≤ x j)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hc
        push_neg at hc
        have := hxs j hc
        linarith
      have := Finset.card_le_card this
      omega
    have := hmono t _ ht hmem
    simpa [hS] using this
  · intro h
    exact le_csSup hbdd h

lemma kth_le {m : ℕ} (x : Fin m → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (V : ℝ)
    (hx : ∀ j, x j ≤ V) : kthHighest x k ≤ V := by
  by_contra h
  push_neg at h
  have := (kth_iff x k hk1 hkm (kthHighest x k)).1 le_rfl
  have hp : 0 < (Finset.univ.filter (fun j => kthHighest x k ≤ x j)).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  linarith [hx j]

lemma kth_nonneg {m : ℕ} (x : Fin m → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ kthHighest x k := by
  rw [kth_iff x k hk1 hkm]
  have : (Finset.univ.filter (fun j => (0:ℝ) ≤ x j)) = Finset.univ := by
    ext j; simp [hx j]
  rw [this]; simpa using hkm

lemma kth_anti {m : ℕ} (x : Fin m → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    kthHighest x (k+1) ≤ kthHighest x k := by
  rw [kth_iff x k hk1 (by omega)]
  have := (kth_iff x (k+1) (by omega) hkm (kthHighest x (k+1))).1 le_rfl
  omega

lemma kth_meas {m : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Measurable (fun x : Fin m → ℝ => kthHighest x k) := by
  refine measurable_of_Ici (fun t => ?_)
  have : (fun x : Fin m → ℝ => kthHighest x k) ⁻¹' Set.Ici t
      = {x | k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq]; exact kth_iff x k hk1 hkm t
  rw [this]
  have hm : Measurable (fun x : Fin m → ℝ => (Finset.univ.filter (fun j => t ≤ x j)).card) := by
    have : (fun x : Fin m → ℝ => (Finset.univ.filter (fun j => t ≤ x j)).card)
        = fun x => ∑ j, if t ≤ x j then 1 else 0 := by
      ext x; rw [Finset.card_filter]
    rw [this]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
        measurable_const measurable_const
  exact measurableSet_le measurable_const hm


section law
variable {V : ℝ} {g : ℝ → ℝ} {ε : ℝ}

lemma law_apply (s : Set ℝ) (hs : MeasurableSet s) :
    valueLaw V g s = ∫⁻ x in s ∩ Set.Icc 0 V, ENNReal.ofReal (g x) := by
  unfold valueLaw
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma law_univ (hg : ValueDensity V g ε) : valueLaw V g Set.univ = 1 := by
  obtain ⟨hV, hc, hε, hlow, hint⟩ := hg
  rw [law_apply _ MeasurableSet.univ, Set.univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Icc)
        (fun v hv => hε.le.trans (hlow v hv))), hint]
  simp

lemma law_compl (s : Set ℝ) (hs : MeasurableSet s) (h : s ∩ Set.Icc 0 V = ∅) :
    valueLaw V g s = 0 := by
  rw [law_apply s hs, h]; simp

lemma law_Ici (hg : ValueDensity V g ε) (c : ℝ) (hc0 : 0 ≤ c) (hcV : c ≤ V) :
    ENNReal.ofReal (ε * (V - c)) ≤ valueLaw V g (Set.Ici c) := by
  obtain ⟨hV, hc, hε, hlow, hint⟩ := hg
  rw [law_apply _ measurableSet_Ici]
  have h1 : Set.Ici c ∩ Set.Icc 0 V = Set.Icc c V := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hc0.trans h1, h2⟩
  rw [h1]
  calc ENNReal.ofReal (ε * (V - c)) = ∫⁻ x in Set.Icc c V, ENNReal.ofReal ε := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hε.le]
    _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro v hv
        exact ENNReal.ofReal_le_ofReal (hlow v ⟨hc0.trans hv.1, hv.2⟩)

lemma law_Iio (hg : ValueDensity V g ε) (c : ℝ) (hc0 : 0 ≤ c) (hcV : c ≤ V) :
    valueLaw V g (Set.Iio c) ≤ ENNReal.ofReal (1 - ε * (V - c)) := by
  haveI : IsProbabilityMeasure (valueLaw V g) := ⟨law_univ hg⟩
  have h1 : valueLaw V g (Set.Iio c) = 1 - valueLaw V g (Set.Ici c) := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
  rw [h1, ENNReal.ofReal_sub _ (by nlinarith [hg.2.2.1]), ENNReal.ofReal_one]
  exact tsub_le_tsub_left (law_Ici hg c hc0 hcV) _

lemma pi_cyl {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : Finset (Fin m)) (c : ℝ) :
    (Measure.pi fun _ : Fin m => μ) {x | ∀ j ∈ T, x j < c} = μ (Set.Iio c) ^ T.card := by
  have : {x : Fin m → ℝ | ∀ j ∈ T, x j < c} =
      Set.pi Set.univ (fun j => if j ∈ T then Set.Iio c else Set.univ) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j; by_cases hj : j ∈ T <;> simp [hj, h j]
    · intro h j hj; simpa [hj] using h j
  rw [this, Measure.pi_pi]
  have : ∀ j : Fin m, μ (if j ∈ T then Set.Iio c else Set.univ) = if j ∈ T then μ (Set.Iio c) else 1 := by
    intro j; by_cases hj : j ∈ T <;> simp [hj]
  simp_rw [this]
  rw [Finset.prod_ite]
  simp

end law


lemma tail_bound {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (hk1 : 1 ≤ k)
    (hkm : k + 1 ≤ m) (c : ℝ) :
    (Measure.pi fun _ : Fin m => μ) {x | kthHighest x (k+1) < c} ≤
      ((m : ENNReal) ^ k) * (μ (Set.Iio c)) ^ (m - k) := by
  set P := Measure.pi fun _ : Fin m => μ
  have hsub : {x : Fin m → ℝ | kthHighest x (k+1) < c} ⊆
      ⋃ T ∈ Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m)), {x | ∀ j ∈ T, x j < c} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have h1 : ¬ (k + 1 ≤ (Finset.univ.filter (fun j => c ≤ x j)).card) := by
      rw [← kth_iff x (k+1) (by omega) hkm c]; exact not_le.2 hx
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun j => c ≤ x j)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter (fun j => ¬ c ≤ x j)) (n := m - k) (by omega)
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, ?_⟩
    intro j hj
    have := hT hj
    simpa using this
  calc P {x | kthHighest x (k+1) < c}
      ≤ P (⋃ T ∈ Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m)), {x | ∀ j ∈ T, x j < c}) :=
        measure_mono hsub
    _ ≤ ∑ T ∈ Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m)), P {x | ∀ j ∈ T, x j < c} :=
        measure_biUnion_finset_le _ _
    _ = ∑ T ∈ Finset.powersetCard (m - k) (Finset.univ : Finset (Fin m)), μ (Set.Iio c) ^ (m - k) := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [pi_cyl, (Finset.mem_powersetCard.1 hT).2]
    _ = ((m.choose (m - k) : ℕ) : ENNReal) * μ (Set.Iio c) ^ (m - k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        simp
    _ ≤ ((m : ENNReal) ^ k) * μ (Set.Iio c) ^ (m - k) := by
        gcongr
        rw [Nat.choose_symm_of_eq_add (by omega : m = (m - k) + k)]
        exact_mod_cast Nat.choose_le_pow m k


lemma ae_in_Icc {V : ℝ} {g : ℝ → ℝ} [IsProbabilityMeasure (valueLaw V g)] (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => valueLaw V g), ∀ j, x j ∈ Set.Icc (0:ℝ) V := by
  rw [ae_all_iff]
  intro j
  have h1 : ∀ᵐ y ∂(valueLaw V g), y ∈ Set.Icc (0:ℝ) V := by
    rw [ae_iff]
    have := law_compl (V := V) (g := g) (Set.Icc 0 V)ᶜ measurableSet_Icc.compl
      (Set.compl_inter_self _)
    exact this
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => valueLaw V g) (i := j)).eventually h1

theorem expected_spacing_tendsto_zero (K : ℕ) (hK : 2 ≤ K)
    (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ) (hg : ValueDensity Vbar g ε) :
    (∀ m : ℕ, K ≤ m →
      Integrable (fun x : Fin m → ℝ => kthHighest x (K - 1) - kthHighest x K)
        (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
    Filter.Tendsto
      (fun m : ℕ => ∫ x : Fin m → ℝ, (kthHighest x (K - 1) - kthHighest x K)
        ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g))
      Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  simp only [Nat.add_sub_cancel]
  haveI : IsProbabilityMeasure (valueLaw Vbar g) := ⟨law_univ hg⟩
  have hV : 0 < Vbar := hg.1
  have hε : 0 < ε := hg.2.2.1
  have hεV : ε * Vbar ≤ 1 := by
    have h := (law_Ici hg 0 le_rfl hV.le).trans prob_le_one
    rw [sub_zero] at h
    exact (ENNReal.ofReal_le_one).1 h
  -- a.e. bounds
  have hD : ∀ m : ℕ, k + 1 ≤ m → ∀ᵐ x ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g),
      0 ≤ kthHighest x k - kthHighest x (k+1) ∧
      kthHighest x k - kthHighest x (k+1) ≤ Vbar - kthHighest x (k+1) ∧
      0 ≤ kthHighest x (k+1) := by
    intro m hm
    filter_upwards [ae_in_Icc (V := Vbar) (g := g) m] with x hx
    have h1 := kth_anti x k hk1 hm
    have h2 := kth_le x k hk1 (by omega) Vbar (fun j => (hx j).2)
    have h3 := kth_nonneg x (k+1) (by omega) hm (fun j => (hx j).1)
    refine ⟨by linarith, by linarith, h3⟩
  have hmeas : ∀ m : ℕ, k + 1 ≤ m →
      Measurable (fun x : Fin m → ℝ => kthHighest x k - kthHighest x (k+1)) := fun m hm =>
    (kth_meas k hk1 (by omega)).sub (kth_meas (k+1) (by omega) hm)
  have hint : ∀ m : ℕ, k + 1 ≤ m →
      Integrable (fun x : Fin m → ℝ => kthHighest x k - kthHighest x (k+1))
        (Measure.pi fun _ : Fin m => valueLaw Vbar g) := by
    intro m hm
    refine Integrable.mono' (integrable_const Vbar) (hmeas m hm).aestronglyMeasurable ?_
    filter_upwards [hD m hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2.1, hx.2.2]
  refine ⟨hint, ?_⟩
  -- integral bound
  have hbound : ∀ m : ℕ, k + 1 ≤ m → ∀ δ : ℝ, 0 < δ → δ ≤ Vbar →
      ∫ x : Fin m → ℝ, (kthHighest x k - kthHighest x (k+1))
          ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g) ≤
        δ + Vbar * ((m : ℝ) ^ k * (1 - ε * δ) ^ (m - k)) := by
    intro m hm δ hδ hδV
    set P := Measure.pi fun _ : Fin m => valueLaw Vbar g with hP
    set E : Set (Fin m → ℝ) := {x | kthHighest x (k+1) < Vbar - δ} with hE
    have hEm : MeasurableSet E :=
      measurableSet_lt (kth_meas (k+1) (by omega) hm) measurable_const
    have h1 : ∫ x, (kthHighest x k - kthHighest x (k+1)) ∂P ≤
        ∫ x, (δ + E.indicator (fun _ => Vbar) x) ∂P := by
      apply integral_mono_ae (hint m hm)
      · exact (integrable_const δ).add ((integrable_const Vbar).indicator hEm)
      · filter_upwards [hD m hm] with x hx
        by_cases hxE : x ∈ E
        · simp only [hxE, Set.indicator_of_mem]
          have := hx.2.2; linarith [hx.2.1]
        · simp only [hxE, Set.indicator_of_notMem, not_false_eq_true]
          simp only [hE, Set.mem_setOf_eq, not_lt] at hxE
          linarith [hx.2.1]
    have h2 : ∫ x, (δ + E.indicator (fun _ => Vbar) x) ∂P = δ + Vbar * (P E).toReal := by
      rw [integral_add (integrable_const δ) ((integrable_const Vbar).indicator hEm)]
      rw [integral_indicator_const _ hEm]
      simp [smul_eq_mul, mul_comm, Measure.real]
    have h3 : P E ≤ ENNReal.ofReal ((m : ℝ) ^ k * (1 - ε * δ) ^ (m - k)) := by
      refine (tail_bound (valueLaw Vbar g) k hk1 hm (Vbar - δ)).trans ?_
      have hq := law_Iio hg (Vbar - δ) (by linarith) (by linarith)
      have e : Vbar - (Vbar - δ) = δ := by ring
      rw [e] at hq
      have hr : 0 ≤ 1 - ε * δ := by nlinarith
      calc ((m : ENNReal) ^ k) * (valueLaw Vbar g (Set.Iio (Vbar - δ))) ^ (m - k)
          ≤ ((m : ENNReal) ^ k) * (ENNReal.ofReal (1 - ε * δ)) ^ (m - k) := by gcongr
        _ = ENNReal.ofReal ((m : ℝ) ^ k * (1 - ε * δ) ^ (m - k)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    have hr : 0 ≤ 1 - ε * δ := by nlinarith
    have h4 : (P E).toReal ≤ (m : ℝ) ^ k * (1 - ε * δ) ^ (m - k) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := by gcongr
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ := min (η / 2) Vbar with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) hV
  have hδV : δ ≤ Vbar := min_le_right _ _
  have hδη : δ ≤ η / 2 := min_le_left _ _
  set r := 1 - ε * δ with hr
  have hr0 : 0 ≤ r := by nlinarith
  have hr1 : r < 1 := by nlinarith [mul_pos hε hδ0]
  set r' := max r (1/2) with hr'
  have hr'0 : 0 < r' := lt_max_of_lt_right (by norm_num)
  have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r') (by rw [abs_of_pos hr'0]; exact hr'1)
  have hlim2 := (hlim.const_mul (Vbar / r' ^ k))
  rw [mul_zero] at hlim2
  have hev := (Metric.tendsto_atTop.1 hlim2) (η / 2) (by linarith)
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N (k+1), fun m hm => ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hmk : k + 1 ≤ m := le_trans (le_max_right _ _) hm
  have h0 : 0 ≤ ∫ x : Fin m → ℝ, (kthHighest x k - kthHighest x (k+1))
          ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g) :=
    integral_nonneg_of_ae (by filter_upwards [hD m hmk] with x hx using hx.1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hb := hbound m hmk δ hδ0 hδV
  have hu := hN m hmN
  rw [Real.dist_eq, sub_zero] at hu
  have hu' := (le_abs_self _).trans_lt hu
  have hkey : (m : ℝ) ^ k * r ^ (m - k) ≤ ((m : ℝ) ^ k * r' ^ m) / r' ^ k := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : r ^ (m - k) ≤ r' ^ (m - k) := pow_le_pow_left₀ hr0 (le_max_left _ _) _
    calc (m : ℝ) ^ k * r ^ (m - k) * r' ^ k ≤ (m : ℝ) ^ k * r' ^ (m - k) * r' ^ k := by gcongr
      _ = (m : ℝ) ^ k * r' ^ m := by
        rw [mul_assoc, pow_sub_mul_pow _ (by omega)]
  have : Vbar * ((m : ℝ) ^ k * r ^ (m - k)) ≤ Vbar / r' ^ k * ((m : ℝ) ^ k * r' ^ m) := by
    calc Vbar * ((m : ℝ) ^ k * r ^ (m - k)) ≤ Vbar * (((m : ℝ) ^ k * r' ^ m) / r' ^ k) := by gcongr
      _ = _ := by ring
  linarith


lemma exists_dev (k : ℕ) (hk1 : 1 ≤ k) (m : ℕ) (hm : k + 1 ≤ m) (V : ℝ) (hV : 0 < V) :
    ∃ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc (0:ℝ) V) ∧
      payoff (k+1) V V x < payoff (k+1) V (V/2) x := by
  refine ⟨fun j => if (j : ℕ) < k then V else 0, ?_, ?_⟩
  · intro j; by_cases h : (j : ℕ) < k <;> simp [h, hV.le]
  set x : Fin m → ℝ := fun j => if (j : ℕ) < k then V else 0 with hx
  have hp : kthHighest x k = V := by
    apply le_antisymm
    · exact kth_le x k hk1 (by omega) V (fun j => by by_cases h : (j : ℕ) < k <;> simp [hx, h, hV.le])
    · rw [kth_iff x k hk1 (by omega)]
      have : (Finset.univ.filter (fun j => V ≤ x j)) = Finset.univ.filter (fun j : Fin m => (j : ℕ) < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]
        by_cases h : (j : ℕ) < k <;> simp [h, hV]
      rw [this, Fin.card_filter_val_lt]; omega
  have hq : kthHighest x (k+1) = 0 := by
    apply le_antisymm
    · by_contra hcon
      push_neg at hcon
      have h1 := (kth_iff x (k+1) (by omega) hm (kthHighest x (k+1))).1 le_rfl
      have : (Finset.univ.filter (fun j => kthHighest x (k+1) ≤ x j)) ⊆
          Finset.univ.filter (fun j : Fin m => (j : ℕ) < k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx] at hj ⊢
        by_contra hc
        simp [hc] at hj
        linarith
      have h2 := Finset.card_le_card this
      rw [Fin.card_filter_val_lt] at h2
      omega
    · exact kth_nonneg x (k+1) (by omega) hm (fun j => by by_cases h : (j : ℕ) < k <;> simp [hx, h, hV.le])
  simp only [payoff, Nat.add_sub_cancel, hp, hq]
  rw [if_pos hV, if_pos (by linarith)]
  rw [min_self, min_eq_left (by linarith)]
  linarith

lemma payoff_diff (k : ℕ) {m : ℕ} (hk1 : 1 ≤ k) (hm : k + 1 ≤ m) (v b : ℝ) (x : Fin m → ℝ) :
    payoff (k+1) v b x ≤ payoff (k+1) v v x + (kthHighest x k - kthHighest x (k+1)) := by
  have hqp := kth_anti x k hk1 hm
  simp only [payoff, Nat.add_sub_cancel]
  set p := kthHighest x k
  set q := kthHighest x (k+1)
  by_cases hb : q < b
  · by_cases hv : q < v
    · rw [if_pos hb, if_pos hv]
      have : q ≤ min b p := le_min hb.le hqp
      have : min v p ≤ v := min_le_left _ _
      have : min v p ≤ p := min_le_right _ _
      linarith
    · rw [if_pos hb, if_neg hv]
      have : q ≤ min b p := le_min hb.le hqp
      push_neg at hv
      linarith
  · rw [if_neg hb]
    split_ifs
    · have : min v p ≤ v := min_le_left _ _
      linarith
    · linarith

lemma payoff_meas (k : ℕ) {m : ℕ} (hk1 : 1 ≤ k) (hm : k + 1 ≤ m) (v b : ℝ) :
    Measurable (fun x : Fin m → ℝ => payoff (k+1) v b x) := by
  have h1 := kth_meas (m := m) k hk1 (by omega)
  have h2 := kth_meas (m := m) (k+1) (by omega) hm
  simp only [payoff, Nat.add_sub_cancel]
  exact Measurable.ite (measurableSet_lt h2 measurable_const)
    (measurable_const.sub (measurable_const.min h1)) measurable_const

lemma payoff_int {V : ℝ} {g : ℝ → ℝ} [IsProbabilityMeasure (valueLaw V g)] (k : ℕ) {m : ℕ}
    (hk1 : 1 ≤ k) (hm : k + 1 ≤ m) (v b : ℝ) (hv : v ∈ Set.Icc 0 V) (hb : b ∈ Set.Icc 0 V) :
    Integrable (fun x : Fin m → ℝ => payoff (k+1) v b x)
      (Measure.pi fun _ : Fin m => valueLaw V g) := by
  refine Integrable.mono' (integrable_const V) (payoff_meas k hk1 hm v b).aestronglyMeasurable ?_
  filter_upwards [ae_in_Icc (V := V) (g := g) m] with x hx
  have h1 := kth_le x k hk1 (by omega) V (fun j => (hx j).2)
  have h2 := kth_nonneg x k hk1 (by omega) (fun j => (hx j).1)
  simp only [payoff, Nat.add_sub_cancel]
  rw [Real.norm_eq_abs]
  split_ifs
  · have : min b (kthHighest x k) ≤ b := min_le_left _ _
    have : 0 ≤ min b (kthHighest x k) := le_min hb.1 h2
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hb.1, hb.2]
  · simp; exact (hv.1.trans hv.2)

theorem result_3 (K : ℕ) (hK : 2 ≤ K) (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ)
    (hg : ValueDensity Vbar g ε) :
    (∀ m : ℕ, K ≤ m → ∃ v ∈ Set.Icc 0 Vbar, ∃ b ∈ Set.Icc 0 Vbar,
      ∃ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc 0 Vbar) ∧
        payoff K v v x < payoff K v b x) ∧
    (∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → K ≤ m →
      ∀ v ∈ Set.Icc 0 Vbar,
        (∀ b ∈ Set.Icc 0 Vbar, Integrable (fun x : Fin m → ℝ => payoff K v b x)
          (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
        |expectedGain K Vbar (valueLaw Vbar g) m v| ≤ η) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  haveI : IsProbabilityMeasure (valueLaw Vbar g) := ⟨law_univ hg⟩
  have hV : 0 < Vbar := hg.1
  obtain ⟨hI, hT⟩ := expected_spacing_tendsto_zero (k+1) hK Vbar g ε hg
  simp only [Nat.add_sub_cancel] at hI hT
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨x, hx, hlt⟩ := exists_dev k hk1 m hm Vbar hV
    exact ⟨Vbar, ⟨hV.le, le_rfl⟩, Vbar / 2, ⟨by linarith, by linarith⟩, x, hx, hlt⟩
  · intro η hη
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hT) η hη
    refine ⟨M, fun m hmM hmK v hv => ⟨fun b hb => payoff_int k hk1 hmK v b hv hb, ?_⟩⟩
    set P := Measure.pi fun _ : Fin m => valueLaw Vbar g
    set ED := ∫ x : Fin m → ℝ, (kthHighest x k - kthHighest x (k+1)) ∂P with hED
    have hED0 : 0 ≤ ED := by
      apply integral_nonneg
      intro x; simp only [Pi.zero_apply]
      linarith [kth_anti x k hk1 hmK]
    have hEDη : ED ≤ η := by
      have := hM m hmM
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans this.le
    have hbd : ∀ b ∈ Set.Icc (0:ℝ) Vbar, ∫ x, payoff (k+1) v b x ∂P ≤
        ∫ x, payoff (k+1) v v x ∂P + ED := by
      intro b hb
      rw [← integral_add (payoff_int k hk1 hmK v v hv hv) (hI m hmK)]
      exact integral_mono (payoff_int k hk1 hmK v b hv hb)
        ((payoff_int k hk1 hmK v v hv hv).add (hI m hmK))
        (fun x => payoff_diff k hk1 hmK v b x)
    unfold expectedGain
    have hne : Nonempty (Set.Icc (0:ℝ) Vbar) := ⟨⟨0, le_rfl, hV.le⟩⟩
    have hbdd : BddAbove (Set.range fun b : Set.Icc (0:ℝ) Vbar => ∫ x, payoff (k+1) v (b:ℝ) x ∂P) :=
      ⟨_, by rintro _ ⟨b, rfl⟩; exact hbd b b.2⟩
    rw [abs_le]
    constructor
    · have := le_ciSup hbdd ⟨v, hv⟩
      linarith
    · have := ciSup_le (fun b : Set.Icc (0:ℝ) Vbar => hbd b b.2)
      linarith

end StableFees.UserGain

open StableFees.UserGain

theorem solution (K : ℕ) (hK : 2 ≤ K) (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ)
    (hg : ValueDensity Vbar g ε) :
    (∀ m : ℕ, K ≤ m → ∃ v ∈ Set.Icc 0 Vbar, ∃ b ∈ Set.Icc 0 Vbar,
      ∃ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc 0 Vbar) ∧
        payoff K v v x < payoff K v b x) ∧
    (∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → K ≤ m →
      ∀ v ∈ Set.Icc 0 Vbar,
        (∀ b ∈ Set.Icc 0 Vbar, Integrable (fun x : Fin m → ℝ => payoff K v b x)
          (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
        |expectedGain K Vbar (valueLaw Vbar g) m v| ≤ η) :=
  result_3 K hK Vbar g ε hg
