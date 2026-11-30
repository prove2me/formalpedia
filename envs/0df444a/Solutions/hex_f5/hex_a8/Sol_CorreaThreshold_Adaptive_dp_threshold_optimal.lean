-- Prove2me | solution 1 for CorreaThreshold.Adaptive.dp_threshold_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T14:11:57.538301+00:00
-- url     : https://prove2.me/submissions/fc4ec286-3f7e-4481-8453-98c900e63420

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting

open CorreaThreshold.Adaptive MeasureTheory ProbabilityTheory

open Classical in
private lemma dpopt_firstReward_succ {k : ℕ} (stop : Fin (k + 1) → Prop) (x : Fin (k + 1) → ℝ) :
    firstReward stop x =
      if stop 0 then x 0 else firstReward (fun j => stop j.succ) (Fin.tail x) := by
  classical
  unfold firstReward
  by_cases h0 : stop 0
  · have hne : (Finset.univ.filter stop).Nonempty := ⟨0, by simp [h0]⟩
    rw [dif_pos hne, if_pos h0]
    congr 1
    exact le_antisymm (Finset.min'_le _ _ (by simp [h0])) (Fin.zero_le _)
  · rw [if_neg h0]
    have hS : Finset.univ.filter stop =
        (Finset.univ.filter (fun j : Fin k => stop j.succ)).map (Fin.succEmb k) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp
    by_cases hT : (Finset.univ.filter (fun j : Fin k => stop j.succ)).Nonempty
    · have hne : (Finset.univ.filter stop).Nonempty := by
        rw [hS]; exact hT.map
      rw [dif_pos hne, dif_pos hT]
      have hmin : (Finset.univ.filter stop).min' hne =
          ((Finset.univ.filter (fun j : Fin k => stop j.succ)).min' hT).succ := by
        apply le_antisymm
        · apply Finset.min'_le
          rw [hS]
          exact Finset.mem_map_of_mem _ (Finset.min'_mem _ hT)
        · have hm : (Finset.univ.filter stop).min' hne ∈ Finset.univ.filter stop :=
            Finset.min'_mem _ _
          generalize (Finset.univ.filter stop).min' hne = m at hm ⊢
          rw [hS] at hm
          obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hm
          rw [← hj']
          simp only [Fin.coe_succEmb, Fin.succ_le_succ_iff]
          exact Finset.min'_le _ _ hj
      rw [hmin]
      rfl
    · have hne : ¬ (Finset.univ.filter stop).Nonempty := by
        rw [hS]; simpa using hT
      rw [dif_neg hne, dif_neg hT]

/-- The reward of the rule stopping at the first index `i` with `x i ∈ P i`. -/
private noncomputable def dpoptR {n : ℕ} (P : Fin n → Set ℝ) (x : Fin n → ℝ) : ℝ :=
  firstReward (fun i => x i ∈ P i) x

private lemma dpoptR_zero (P : Fin 0 → Set ℝ) (x : Fin 0 → ℝ) : dpoptR P x = 0 := by
  classical
  unfold dpoptR firstReward
  rw [dif_neg]
  simp

open Classical in
private lemma dpoptR_succ {k : ℕ} (P : Fin (k + 1) → Set ℝ) (x : Fin (k + 1) → ℝ) :
    dpoptR P x = if x 0 ∈ P 0 then x 0 else dpoptR (fun j => P j.succ) (Fin.tail x) := by
  unfold dpoptR
  rw [dpopt_firstReward_succ]
  rfl

open Classical in
private lemma dpoptR_measurable : ∀ {n : ℕ} (P : Fin n → Set ℝ), (∀ i, MeasurableSet (P i)) →
    Measurable (dpoptR P)
  | 0, P, _ => by
    have : dpoptR P = fun _ => 0 := funext (fun x => dpoptR_zero P x)
    rw [this]; exact measurable_const
  | k + 1, P, hP => by
    have : dpoptR P = fun x => if x 0 ∈ P 0 then x 0 else
        dpoptR (fun j => P j.succ) (Fin.tail x) := funext (fun x => dpoptR_succ P x)
    rw [this]
    have htail : Measurable (fun x : Fin (k + 1) → ℝ => Fin.tail x) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply _)
    exact Measurable.ite ((hP 0).preimage (measurable_pi_apply 0)) (measurable_pi_apply 0)
      ((dpoptR_measurable (fun j => P j.succ) (fun j => hP j.succ)).comp htail)

private instance dpopt_iid_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (SamuelCahnProphet.IID.iidLaw μ k) := by
  unfold SamuelCahnProphet.IID.iidLaw; infer_instance

open Classical in
private lemma dpopt_value_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}
    (P : Fin (k + 1) → Set ℝ) (hP : ∀ i, MeasurableSet (P i)) :
    ∫⁻ x, ENNReal.ofReal (dpoptR P x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1)) =
      ∫⁻ a, (if a ∈ P 0 then ENNReal.ofReal a else
        ∫⁻ y, ENNReal.ofReal (dpoptR (fun j => P j.succ) y)
          ∂(SamuelCahnProphet.IID.iidLaw μ k)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp : MeasurePreserving e (SamuelCahnProphet.IID.iidLaw μ (k + 1))
      (μ.prod (SamuelCahnProphet.IID.iidLaw μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
  let G : ℝ × (Fin k → ℝ) → ENNReal := fun p =>
    if p.1 ∈ P 0 then ENNReal.ofReal p.1 else
      ENNReal.ofReal (dpoptR (fun j => P j.succ) p.2)
  have hG : Measurable G := by
    refine Measurable.ite ((hP 0).preimage measurable_fst) ?_ ?_
    · exact ENNReal.measurable_ofReal.comp measurable_fst
    · exact ENNReal.measurable_ofReal.comp
        ((dpoptR_measurable _ (fun j => hP j.succ)).comp measurable_snd)
  have hpt : ∀ x, ENNReal.ofReal (dpoptR P x) = G (e x) := by
    intro x
    have he : e x = (x 0, Fin.tail x) := by
      refine Prod.ext rfl (funext fun j => ?_)
      simp [e, Fin.tail]
    rw [dpoptR_succ, he]
    simp only [G]
    split_ifs <;> rfl
  calc ∫⁻ x, ENNReal.ofReal (dpoptR P x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1))
      = ∫⁻ x, G (e x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1)) := by
        simp_rw [hpt]
    _ = ∫⁻ p, G p ∂(μ.prod (SamuelCahnProphet.IID.iidLaw μ k)) :=
        hmp.lintegral_comp_emb e.measurableEmbedding G
    _ = ∫⁻ a, ∫⁻ y, G (a, y) ∂(SamuelCahnProphet.IID.iidLaw μ k) ∂μ :=
        lintegral_prod G hG.aemeasurable
    _ = _ := by
        congr 1
        funext a
        simp only [G]
        split_ifs
        · simp [SamuelCahnProphet.IID.iidLaw]
        · rfl

private lemma dpopt_dpW_nonneg (μ : Measure ℝ) : ∀ k, 0 ≤ dpW μ k
  | 0 => le_refl _
  | k + 1 => by
    show 0 ≤ ∫ x, max x (dpW μ k) ∂μ
    exact integral_nonneg (fun x => (dpopt_dpW_nonneg μ k).trans (le_max_right _ _))

private lemma dpopt_dpW_succ (μ : Measure ℝ) (hμint : Integrable (fun x : ℝ => x) μ)
    [IsProbabilityMeasure μ] (k : ℕ) :
    ENNReal.ofReal (dpW μ (k + 1)) = ∫⁻ a, ENNReal.ofReal (max a (dpW μ k)) ∂μ := by
  show ENNReal.ofReal (∫ x, max x (dpW μ k) ∂μ) = _
  have hint : Integrable (fun x : ℝ => max x (dpW μ k)) μ :=
    hμint.sup (integrable_const (dpW μ k))
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall
    (fun x => (dpopt_dpW_nonneg μ k).trans (le_max_right _ _))

private lemma dpopt_tauDP_zero (μ : Measure ℝ) (k : ℕ) : tauDP μ (k + 1) 0 = dpW μ k := by
  simp [tauDP]

private lemma dpopt_tauDP_succ (μ : Measure ℝ) (k : ℕ) (j : Fin k) :
    tauDP μ (k + 1) j.succ = tauDP μ k j := by
  simp only [tauDP, Fin.val_succ]
  congr 1
  omega

open Classical in
private lemma dpopt_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμint : Integrable (fun x : ℝ => x) μ) :
    ∀ (k : ℕ) (P : Fin k → Set ℝ), (∀ i, MeasurableSet (P i)) →
      ∫⁻ x, ENNReal.ofReal (dpoptR P x) ∂(SamuelCahnProphet.IID.iidLaw μ k) ≤
        ENNReal.ofReal (dpW μ k)
  | 0, P, _ => by
    simp [dpoptR_zero]
  | k + 1, P, hP => by
    rw [dpopt_value_succ μ P hP, dpopt_dpW_succ μ hμint k]
    apply lintegral_mono
    intro a
    dsimp only
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · exact (dpopt_upper μ hμint k _ (fun j => hP j.succ)).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

open Classical in
private lemma dpopt_exact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμint : Integrable (fun x : ℝ => x) μ) :
    ∀ (k : ℕ) (P : Fin k → Set ℝ), (∀ i, MeasurableSet (P i)) →
      (∀ i, Set.Ioi (tauDP μ k i) ⊆ P i ∧ P i ⊆ Set.Ici (tauDP μ k i)) →
      ∫⁻ x, ENNReal.ofReal (dpoptR P x) ∂(SamuelCahnProphet.IID.iidLaw μ k) =
        ENNReal.ofReal (dpW μ k)
  | 0, P, _, _ => by
    simp [dpoptR_zero, dpW]
  | k + 1, P, hP, hsand => by
    rw [dpopt_value_succ μ P hP, dpopt_dpW_succ μ hμint k]
    have ih := dpopt_exact μ hμint k (fun j => P j.succ) (fun j => hP j.succ)
      (fun j => by rw [← dpopt_tauDP_succ μ k j]; exact hsand j.succ)
    rw [ih]
    congr 1
    funext a
    have h0 := hsand 0
    rw [dpopt_tauDP_zero] at h0
    split_ifs with ha
    · have : dpW μ k ≤ a := h0.2 ha
      rw [max_eq_left this]
    · have : a ≤ dpW μ k := by
        by_contra hlt
        exact ha (h0.1 (lt_of_not_ge hlt))
      rw [max_eq_right this]

private lemma dpopt_stopReward_eq {n : ℕ} (τ : Fin n → ℝ) :
    stopReward τ = dpoptR (fun i => Set.Ici (τ i)) := rfl

private lemma dpopt_stopRewardMixed_eq {n : ℕ} (τ : Fin n → ℝ) (σ : Fin n → Bool) :
    stopRewardMixed τ σ = dpoptR (fun i => if σ i then Set.Ioi (τ i) else Set.Ici (τ i)) := by
  funext x
  unfold stopRewardMixed dpoptR
  congr 1
  funext i
  by_cases h : σ i <;> simp [h]

private lemma dpopt_mixed_meas {n : ℕ} (τ : Fin n → ℝ) (σ : Fin n → Bool) (i : Fin n) :
    MeasurableSet (if σ i then Set.Ioi (τ i) else Set.Ici (τ i)) := by
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Ici

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hμint : Integrable (fun x : ℝ => x) μ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n) = ENNReal.ofReal (dpW μ n) ∧
      (∀ σ : Fin n → Bool,
        ∫⁻ x, ENNReal.ofReal (stopRewardMixed (tauDP μ n) σ x) ∂(SamuelCahnProphet.IID.iidLaw μ n) =
          ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n)) ∧
      ∀ (τ : Fin n → ℝ) (σ : Fin n → Bool),
        ∫⁻ x, ENNReal.ofReal (stopRewardMixed τ σ x) ∂(SamuelCahnProphet.IID.iidLaw μ n) ≤
          ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n) =
      ENNReal.ofReal (dpW μ n) := by
    rw [dpopt_stopReward_eq]
    exact dpopt_exact μ hμint n _ (fun i => measurableSet_Ici)
      (fun i => ⟨Set.Ioi_subset_Ici_self, le_refl _⟩)
  refine ⟨h1, ?_, ?_⟩
  · intro σ
    rw [h1, dpopt_stopRewardMixed_eq]
    refine dpopt_exact μ hμint n _ (dpopt_mixed_meas _ σ) (fun i => ?_)
    split_ifs
    · exact ⟨le_refl _, Set.Ioi_subset_Ici_self⟩
    · exact ⟨Set.Ioi_subset_Ici_self, le_refl _⟩
  · intro τ σ
    rw [h1, dpopt_stopRewardMixed_eq]
    exact dpopt_upper μ hμint n _ (dpopt_mixed_meas τ σ)
