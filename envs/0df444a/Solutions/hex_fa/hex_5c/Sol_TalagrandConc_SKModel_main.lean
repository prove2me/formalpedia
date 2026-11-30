-- Prove2me | solution 1 for TalagrandConc.SKModel.main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:19:50.762503+00:00
-- url     : https://prove2.me/submissions/e3d32ff5-d1e1-4551-9fbe-037a30c32912

import Mathlib
import Definitions.hex_84.hex_2f.Def_TalagrandConc_SKModel_Basic
import Theorems.hex_be.hex_a4.Thm_TalagrandConc_SKModel_first_moment
import Theorems.hex_de.hex_f6.Thm_TalagrandConc_SKModel_second_moment
import Theorems.hex_91.hex_a2.Thm_TalagrandConc_SKModel_median_deviation

open MeasureTheory

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

lemma sum_spin_mul_spin {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ∑ ε : Fin N → Bool, spin ε i * spin ε j = 0 := by
  classical
  set fl : (Fin N → Bool) → (Fin N → Bool) := fun ε => Function.update ε i (!ε i) with hfl
  have hinv : Function.Involutive fl := by
    intro ε; funext k
    by_cases hk : k = i
    · subst hk; simp [hfl]
    · simp [hfl, Function.update_of_ne hk]
  have hval : ∀ ε, spin (fl ε) i * spin (fl ε) j = -(spin ε i * spin ε j) := by
    intro ε
    have h1 : spin (fl ε) i = - spin ε i := by
      simp only [spin, hfl, Function.update_self]
      cases ε i <;> simp
    have h2 : spin (fl ε) j = spin ε j := by
      simp only [spin, hfl, Function.update_of_ne (Ne.symm hij)]
    rw [h1, h2]; ring
  have hs : ∑ ε : Fin N → Bool, spin ε i * spin ε j =
      ∑ ε : Fin N → Bool, spin (fl ε) i * spin (fl ε) j :=
    (Fintype.sum_bijective fl hinv.bijective _ _ (fun _ => rfl)).symm
  simp only [hval, Finset.sum_neg_distrib] at hs
  linarith

lemma one_le_partitionFunction (N : ℕ) (β : ℝ) (h : Interaction N → ℝ) :
    1 ≤ partitionFunction N β h := by
  unfold partitionFunction
  have hsum : ∑ ε : Fin N → Bool, (β / Real.sqrt N) *
      ∑ p : Interaction N, h p * spin ε p.1.1 * spin ε p.1.2 = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ p : Interaction N, ∑ ε : Fin N → Bool, h p * spin ε p.1.1 * spin ε p.1.2 = 0 := by
      intro p
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, sum_spin_mul_spin _ _ (ne_of_lt p.2), mul_zero]
    simp [this]
  have hge : ∑ ε : Fin N → Bool, (1 + (β / Real.sqrt N) *
      ∑ p : Interaction N, h p * spin ε p.1.1 * spin ε p.1.2) ≤
      ∑ ε : Fin N → Bool, Real.exp ((β / Real.sqrt N) *
        ∑ p : Interaction N, h p * spin ε p.1.1 * spin ε p.1.2) :=
    Finset.sum_le_sum (fun ε _ => by linarith [Real.add_one_le_exp ((β / Real.sqrt N) *
        ∑ p : Interaction N, h p * spin ε p.1.1 * spin ε p.1.2)])
  rw [Finset.sum_add_distrib, hsum, add_zero] at hge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hge
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ h2]
  push_cast at hge
  linarith

lemma partitionFunction_pos' (N : ℕ) (β : ℝ) (h : Interaction N → ℝ) :
    0 < partitionFunction N β h := lt_of_lt_of_le one_pos (one_le_partitionFunction N β h)

lemma freeEnergy_nonneg (N : ℕ) (β : ℝ) (h : Interaction N → ℝ) :
    0 ≤ freeEnergy N β h := Real.log_nonneg (one_le_partitionFunction N β h)

lemma freeEnergy_le (N : ℕ) (β : ℝ) (h : Interaction N → ℝ) :
    freeEnergy N β h ≤ partitionFunction N β h := by
  unfold freeEnergy
  have := Real.log_le_sub_one_of_pos (partitionFunction_pos' N β h)
  linarith

lemma measurable_freeEnergy (N : ℕ) (β : ℝ) : Measurable (freeEnergy N β) := by
  unfold freeEnergy partitionFunction; fun_prop

lemma measurable_partitionFunction (N : ℕ) (β : ℝ) : Measurable (partitionFunction N β) := by
  unfold partitionFunction; fun_prop

instance couplingLaw_isProb (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (couplingLaw N ν) := by
  unfold couplingLaw; infer_instance

lemma integrable_freeEnergy (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hZ : Integrable (partitionFunction N β) (couplingLaw N ν)) :
    Integrable (freeEnergy N β) (couplingLaw N ν) := by
  refine hZ.mono' (measurable_freeEnergy N β).aestronglyMeasurable ?_
  filter_upwards with h
  rw [Real.norm_eq_abs, abs_of_nonneg (freeEnergy_nonneg N β h)]
  exact freeEnergy_le N β h

/-- Existence of a median of a real random variable. -/
lemma exists_median {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) :
    ∃ M : ℝ, (μ {ω | X ω ≤ M}).toReal ≥ 1 / 2 ∧ (μ {ω | M ≤ X ω}).toReal ≥ 1 / 2 := by
  set S : Set ℝ := {x | (1 / 2 : ENNReal) ≤ μ {ω | X ω ≤ x}} with hS
  have hmono : ∀ x y, x ≤ y → μ {ω | X ω ≤ x} ≤ μ {ω | X ω ≤ y} := by
    intro x y hxy
    exact measure_mono (fun ω (hω : X ω ≤ x) => (hω.trans hxy : X ω ≤ y))
  -- S nonempty
  have hne : S.Nonempty := by
    have hmon : Monotone (fun n : ℕ => {ω | X ω ≤ (n : ℝ)}) := by
      intro m n hmn ω (hω : X ω ≤ m)
      exact (hω.trans (by exact_mod_cast hmn) : X ω ≤ n)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmon
    have hU : (⋃ n : ℕ, {ω | X ω ≤ (n : ℝ)}) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (X ω); exact ⟨n, hn⟩
    rw [hU, measure_univ] at ht
    have hev := (ht.eventually (lt_mem_nhds (show (1 / 2 : ENNReal) < 1 by
      rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num)))
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, le_of_lt hn⟩
  -- S bounded below
  have hbdd : BddBelow S := by
    have hanti : Antitone (fun n : ℕ => {ω | X ω ≤ -(n : ℝ)}) := by
      intro m n hmn ω (hω : X ω ≤ -(n : ℝ))
      have : -(n : ℝ) ≤ -(m : ℝ) := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact (hω.trans this : X ω ≤ -(m : ℝ))
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurableSet_le hX measurable_const).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ n : ℕ, {ω | X ω ≤ -(n : ℝ)}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-X ω); exact ⟨n, by linarith⟩
    rw [hI, measure_empty] at ht
    have hev := ht.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 / 2 by norm_num))
    obtain ⟨n, hn⟩ := hev.exists
    refine ⟨-(n : ℝ), fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have := (hx : (1 / 2 : ENNReal) ≤ μ {ω | X ω ≤ x}).trans (hmono _ _ hlt.le)
    exact absurd hn (not_lt.mpr this)
  set M := sInf S with hM
  refine ⟨M, ?_, ?_⟩
  · -- right continuity
    have hanti : Antitone (fun n : ℕ => {ω | X ω ≤ M + 1 / ((n : ℝ) + 1)}) := by
      intro m n hmn ω (hω : X ω ≤ M + 1 / ((n : ℝ) + 1))
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact (by linarith : X ω ≤ M + 1 / ((m : ℝ) + 1))
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurableSet_le hX measurable_const).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ n : ℕ, {ω | X ω ≤ M + 1 / ((n : ℝ) + 1)}) = {ω | X ω ≤ M} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (X ω - M))
        have hpos : 0 < X ω - M := by linarith
        have := h n
        have h2 : 1 / ((n : ℝ) + 1) < X ω - M := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hn
          nlinarith
        linarith
      · intro h n; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hI] at ht
    have hge : ∀ n : ℕ, (1 / 2 : ENNReal) ≤ μ {ω | X ω ≤ M + 1 / ((n : ℝ) + 1)} := by
      intro n
      have hlt : M < M + 1 / ((n : ℝ) + 1) := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨y, hy, hyl⟩ := exists_lt_of_csInf_lt hne hlt
      exact (hy : (1 / 2 : ENNReal) ≤ _).trans (hmono _ _ hyl.le)
    have := ge_of_tendsto ht (Filter.Eventually.of_forall hge)
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) this
    simpa using h2
  · -- left limit
    have hmon : Monotone (fun n : ℕ => {ω | X ω ≤ M - 1 / ((n : ℝ) + 1)}) := by
      intro m n hmn ω (hω : X ω ≤ M - 1 / ((m : ℝ) + 1))
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact (by linarith : X ω ≤ M - 1 / ((n : ℝ) + 1))
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmon
    have hU : (⋃ n : ℕ, {ω | X ω ≤ M - 1 / ((n : ℝ) + 1)}) = {ω | X ω < M} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro h
        have hpos : 0 < M - X ω := by linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (M - X ω))
        refine ⟨n, ?_⟩
        have h2 : 1 / ((n : ℝ) + 1) < M - X ω := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hn
          nlinarith
        linarith
    rw [hU] at ht
    have hle : ∀ n : ℕ, μ {ω | X ω ≤ M - 1 / ((n : ℝ) + 1)} ≤ (1 / 2 : ENNReal) := by
      intro n
      have hlt : M - 1 / ((n : ℝ) + 1) < M := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hnot : M - 1 / ((n : ℝ) + 1) ∉ S := fun hmem => absurd (csInf_le hbdd hmem) (not_le.mpr hlt)
      simp only [hS, Set.mem_ofPred_eq, not_le] at hnot
      exact hnot.le
    have hlim := le_of_tendsto ht (Filter.Eventually.of_forall hle)
    have hc : {ω | M ≤ X ω} = {ω | X ω < M}ᶜ := by ext ω; simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_lt hX measurable_const)]
    have h1 : (1 / 2 : ENNReal) ≤ 1 - μ {ω | X ω < M} := by
      rw [ENNReal.le_sub_iff_add_le_left (measure_ne_top _ _) (prob_le_one)]
      calc μ {ω | X ω < M} + 1 / 2 ≤ 1 / 2 + 1 / 2 := by gcongr
        _ = 1 := ENNReal.add_halves 1
    have h2 := ENNReal.toReal_mono (by simp) h1
    simpa using h2

end TalagrandConc.SKModel.MainAux

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

/-- `E F ≤ log E Z`. -/
lemma mean_le_log (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hZ : Integrable (partitionFunction N β) (couplingLaw N ν)) :
    ∫ h, freeEnergy N β h ∂(couplingLaw N ν) ≤
      Real.log (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) := by
  set m := ∫ h, partitionFunction N β h ∂(couplingLaw N ν)
  have hm : 0 < m := by
    have : (1 : ℝ) ≤ m := by
      have := integral_mono (integrable_const (1 : ℝ)) hZ
        (fun h => one_le_partitionFunction N β h)
      simpa using this
    linarith
  have hpt : ∀ h, freeEnergy N β h ≤ partitionFunction N β h / m + Real.log m - 1 := by
    intro h
    have hz := partitionFunction_pos' N β h
    have := Real.log_le_sub_one_of_pos (div_pos hz hm)
    rw [Real.log_div hz.ne' hm.ne'] at this
    unfold freeEnergy; linarith
  have hI1 : Integrable (fun h => partitionFunction N β h / m) (couplingLaw N ν) := hZ.div_const m
  have hI : Integrable (fun h => partitionFunction N β h / m + Real.log m - 1) (couplingLaw N ν) :=
    (hI1.add (integrable_const _)).sub (integrable_const _)
  have := integral_mono (integrable_freeEnergy N ν β hZ) hI hpt
  have hI2 : Integrable (fun h => partitionFunction N β h / m + Real.log m) (couplingLaw N ν) :=
    hI1.add (integrable_const _)
  rw [integral_sub hI2 (integrable_const _), integral_add hI1 (integrable_const _),
    integral_div] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  rw [div_self hm.ne'] at this
  linarith

/-- A median is at most `log (2 E Z)`. -/
lemma median_le_log (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M : ℝ)
    (hZ : Integrable (partitionFunction N β) (couplingLaw N ν))
    (hM : IsMedian N ν β M) :
    M ≤ Real.log (2 * ∫ h, partitionFunction N β h ∂(couplingLaw N ν)) := by
  set m := ∫ h, partitionFunction N β h ∂(couplingLaw N ν)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun h => (partitionFunction_pos' N β h).le)) hZ (Real.exp M)
  have hset : {h | Real.exp M ≤ partitionFunction N β h} = {h | M ≤ freeEnergy N β h} := by
    ext h; simp only [Set.mem_setOf_eq, freeEnergy]
    rw [Real.le_log_iff_exp_le (partitionFunction_pos' N β h)]
  rw [hset] at hmark
  have h2 := hM.2
  rw [ge_iff_le, ← measureReal_def] at h2
  have hE := Real.exp_pos M
  have hm : Real.exp M / 2 ≤ m := by nlinarith
  have hpos : 0 < 2 * m := by linarith
  rw [Real.le_log_iff_exp_le hpos]
  linarith

/-- Paley–Zygmund for `Z`. -/
lemma paley_zygmund (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hZ : Integrable (partitionFunction N β) (couplingLaw N ν))
    (hZ2 : Integrable (fun h => partitionFunction N β h ^ 2) (couplingLaw N ν)) :
    (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ^ 2 ≤
      4 * (∫ h, partitionFunction N β h ^ 2 ∂(couplingLaw N ν)) *
        (couplingLaw N ν).real
          {h | (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) / 2 ≤ partitionFunction N β h} := by
  set μ := couplingLaw N ν
  set m := ∫ h, partitionFunction N β h ∂μ
  set q := ∫ h, partitionFunction N β h ^ 2 ∂μ
  set B := {h | m / 2 ≤ partitionFunction N β h}
  have hm : 1 ≤ m := by
    have := integral_mono (integrable_const (1 : ℝ)) hZ (fun h => one_le_partitionFunction N β h)
    simpa using this
  have hq : 1 ≤ q := by
    have := integral_mono (integrable_const (1 : ℝ)) hZ2 (fun h => by
      have := one_le_partitionFunction N β h; nlinarith)
    simpa using this
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_partitionFunction N β)
  set c := 2 * q / m with hc
  have hc0 : 0 < c := by positivity
  have hq2 : q / (2 * c) = m / 4 := by rw [hc]; field_simp; ring
  have hcm : c * m = 2 * q := by rw [hc]; field_simp
  clear_value c
  have hpt : ∀ h, partitionFunction N β h ≤
      m / 2 + partitionFunction N β h ^ 2 / (2 * c) + c / 2 * B.indicator (fun _ => (1:ℝ)) h := by
    intro h
    have hz := partitionFunction_pos' N β h
    by_cases hh : h ∈ B
    · rw [Set.indicator_of_mem hh]
      simp only [mul_one]
      have : partitionFunction N β h ≤ partitionFunction N β h ^ 2 / (2 * c) + c / 2 := by
        have h2c : (0:ℝ) < 2 * c := by linarith
        rw [div_add' _ _ _ h2c.ne', le_div_iff₀ h2c]
        nlinarith [sq_nonneg (partitionFunction N β h - c)]
      linarith
    · rw [Set.indicator_of_notMem hh]
      simp only [B, Set.mem_setOf_eq, not_le] at hh
      have : 0 ≤ partitionFunction N β h ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
  have hind : Integrable (fun h => B.indicator (fun _ => (1:ℝ)) h) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hJ1 : Integrable (fun h => m / 2 + partitionFunction N β h ^ 2 / (2 * c)) μ :=
    (integrable_const (m / 2)).add (hZ2.div_const (2 * c))
  have hJ2 : Integrable (fun h => c / 2 * B.indicator (fun _ => (1:ℝ)) h) μ :=
    hind.const_mul (c / 2)
  have hJ : Integrable (fun h => m / 2 + partitionFunction N β h ^ 2 / (2 * c) +
      c / 2 * B.indicator (fun _ => (1:ℝ)) h) μ := hJ1.add hJ2
  have := integral_mono hZ hJ hpt
  rw [integral_add hJ1 hJ2, integral_add (integrable_const _) (hZ2.div_const _),
    integral_div, integral_const_mul, integral_indicator_const _ hB] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at this
  -- this : m ≤ m/2 + q/(2c) + c/2 * P(B)
  have hdiv : ∫ a, partitionFunction N β a ^ 2 / (2 * c) ∂μ = q / (2 * c) := integral_div _ _
  rw [hdiv, hq2] at this
  change m ≤ _ at this
  have h3 : m / 4 ≤ c / 2 * μ.real B := by linarith
  have h4 : m / 4 * m ≤ c / 2 * μ.real B * m := mul_le_mul_of_nonneg_right h3 (by linarith)
  have e : c / 2 * μ.real B * m = q * μ.real B := by
    have : c / 2 * μ.real B * m = (c * m) / 2 * μ.real B := by ring
    rw [this, hcm]; ring
  rw [e] at h4
  nlinarith

end TalagrandConc.SKModel.MainAux

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

lemma median_nonneg (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M : ℝ)
    (hM : IsMedian N ν β M) : 0 ≤ M := by
  by_contra hlt
  push Not at hlt
  have h1 := hM.1
  have : {h | freeEnergy N β h ≤ M} = ∅ := by
    ext h; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [freeEnergy_nonneg N β h]
  rw [this] at h1; simp at h1; linarith

/-- Lower bound on a median from Paley–Zygmund and the median deviation inequality. -/
lemma median_lower_core (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M K₂ : ℝ)
    (hN : 2 ≤ N) (hβ : 0 < β) (hβ1 : β < 1) (hlaw : AdmissibleLaw ν) (htails : LightTails ν)
    (hK₂ : 1 ≤ K₂) (hZ : Integrable (partitionFunction N β) (couplingLaw N ν))
    (hPZ : (1 - β ^ 2) / (4 * K₂) ≤ (couplingLaw N ν).real
      {h | (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) / 2 ≤ partitionFunction N β h})
    (hM : IsMedian N ν β M)
    (hrange : 2 * Real.log (16 * K₂ / (1 - β ^ 2)) ≤ N * (N - 1)) :
    Real.log ((∫ h, partitionFunction N β h ∂(couplingLaw N ν)) / 2) -
      β * Real.sqrt (32 * (N - 1) * Real.log (16 * K₂ / (1 - β ^ 2))) ≤ M := by
  set m := ∫ h, partitionFunction N β h ∂(couplingLaw N ν) with hm
  set Λ := Real.log (16 * K₂ / (1 - β ^ 2)) with hΛ
  have hb2 : 0 < 1 - β ^ 2 := by nlinarith
  have hb2' : 1 - β ^ 2 ≤ 1 := by nlinarith
  have hratio : 16 ≤ 16 * K₂ / (1 - β ^ 2) := by
    rw [le_div_iff₀ hb2]; nlinarith
  have hΛpos : 0 < Λ := Real.log_pos (by linarith)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N - 1 := by linarith
  set u := β * Real.sqrt (32 * (N - 1) * Λ) with hu
  have hsq : Real.sqrt (32 * (N - 1) * Λ) ^ 2 = 32 * (N - 1) * Λ :=
    Real.sq_sqrt (by positivity)
  have hu0 : 0 < u := by
    have : 0 < Real.sqrt (32 * (N - 1) * Λ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hu2 : u ^ 2 = β ^ 2 * (32 * (N - 1) * Λ) := by rw [hu, mul_pow, hsq]
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have humax : u ≤ 4 * β * Real.sqrt N * (N - 1) := by
    rw [← sq_le_sq₀ hu0.le (by positivity)]
    rw [hu2]
    have : (4 * β * Real.sqrt N * (N - 1)) ^ 2 = 16 * β ^ 2 * N * (N - 1) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hsN]; ring
    rw [this]
    have h1 : (0:ℝ) ≤ β ^ 2 * (N - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrange h1]
  by_contra hlt
  push Not at hlt
  have hmpos : 0 < m := by
    have := integral_mono (integrable_const (1 : ℝ)) hZ (fun h => one_le_partitionFunction N β h)
    simp at this; linarith
  clear_value m
  have hsub : {h | m / 2 ≤ partitionFunction N β h} ⊆ {h | M + u ≤ freeEnergy N β h} := by
    intro h hh
    simp only [Set.mem_setOf_eq] at hh ⊢
    have := Real.log_le_log (by linarith) hh
    unfold freeEnergy; linarith
  have hmd := (median_deviation N ν β M u hN hβ hlaw htails hM hu0 humax).1
  rw [← measureReal_def] at hmd
  have hexp : -(u ^ 2) / (32 * β ^ 2 * (N - 1)) = -Λ := by
    rw [hu2]
    have : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by linarith)] at hmd
  have h1 := (hPZ.trans (measureReal_mono hsub)).trans hmd
  have h2 : 2 * (16 * K₂ / (1 - β ^ 2))⁻¹ = (1 - β ^ 2) / (8 * K₂) := by
    field_simp; ring
  rw [h2] at h1
  have h3 : (1 - β ^ 2) / (8 * K₂) < (1 - β ^ 2) / (4 * K₂) := by
    apply div_lt_div_of_pos_left hb2 (by positivity) (by linarith)
  linarith

end TalagrandConc.SKModel.MainAux

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

/-- Pointwise tail bound used in the layer-cake estimate. -/
lemma lower_tail_bound (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M b t : ℝ)
    (hN : 2 ≤ N) (hβ : 0 < β) (hβ1 : β < 1) (hlaw : AdmissibleLaw ν) (htails : LightTails ν)
    (hM : IsMedian N ν β M) (hb : 0 ≤ b) (hMb : M ≤ b + N / 4) (ht : 0 < t) :
    (couplingLaw N ν).real {h | freeEnergy N β h < M - t} ≤
      2 * Real.exp (b ^ 2 / 16) * Real.exp (-(1 / (32 * N)) * t ^ 2) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N - 1 := by linarith
  have hE1 : 1 ≤ Real.exp (b ^ 2 / 16) := Real.one_le_exp (by positivity)
  have hg0 : 0 ≤ 2 * Real.exp (b ^ 2 / 16) * Real.exp (-(1 / (32 * N)) * t ^ 2) := by positivity
  by_cases htM : M ≤ t
  · have : {h | freeEnergy N β h < M - t} = ∅ := by
      ext h; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [freeEnergy_nonneg N β h]
    rw [this]; simpa using hg0
  push Not at htM
  set umax := 4 * β * Real.sqrt N * (N - 1) with humax
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hsNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
  have humax0 : 0 < umax := by positivity
  by_cases htu : t ≤ umax
  · have hmd := (median_deviation N ν β M t hN hβ hlaw htails hM ht htu).2
    rw [← measureReal_def] at hmd
    have hsub : {h | freeEnergy N β h < M - t} ⊆ {h | freeEnergy N β h ≤ M - t} :=
      fun h (hh : freeEnergy N β h < M - t) => (le_of_lt hh : freeEnergy N β h ≤ M - t)
    refine (measureReal_mono hsub).trans (hmd.trans ?_)
    have hexp : Real.exp (-(t ^ 2) / (32 * β ^ 2 * (N - 1))) ≤
        Real.exp (-(1 / (32 * N)) * t ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hb2 : β ^ 2 < 1 := by nlinarith
      have h1 : β ^ 2 * (N - 1) ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hb2.le hN1.le]
      have h2 : t ^ 2 / (32 * N) ≤ t ^ 2 / (32 * β ^ 2 * (N - 1)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      have e1 : -(t ^ 2) / (32 * β ^ 2 * (N - 1)) = -(t ^ 2 / (32 * β ^ 2 * (N - 1))) := by ring
      have e2 : -(1 / (32 * N)) * t ^ 2 = -(t ^ 2 / (32 * N)) := by ring
      rw [e1, e2]; linarith
    nlinarith [Real.exp_pos (-(1 / (32 * N)) * t ^ 2)]
  · push Not at htu
    have hmd := (median_deviation N ν β M umax hN hβ hlaw htails hM humax0 le_rfl).2
    rw [← measureReal_def] at hmd
    have hsub : {h | freeEnergy N β h < M - t} ⊆ {h | freeEnergy N β h ≤ M - umax} :=
      fun h (hh : freeEnergy N β h < M - t) => (by linarith : freeEnergy N β h ≤ M - umax)
    refine (measureReal_mono hsub).trans (hmd.trans ?_)
    have hval : -(umax ^ 2) / (32 * β ^ 2 * (N - 1)) = -(N * (N - 1) / 2) := by
      rw [humax]
      have : (4 * β * Real.sqrt N * (N - 1)) ^ 2 = 16 * β ^ 2 * N * (N - 1) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hsN]; ring
      rw [this]; field_simp; ring
    rw [hval, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    -- t < M ≤ b + N/4
    have htb' : t ≤ b + N / 4 := by linarith
    have htb'' := mul_le_mul htb' htb' ht.le (by positivity)
    have htb : t ^ 2 ≤ 2 * b ^ 2 + N ^ 2 / 8 := by nlinarith [sq_nonneg (b - N / 4)]
    have key : t ^ 2 ≤ 32 * N * (b ^ 2 / 16 + N * (N - 1) / 2) := by nlinarith
    have : t ^ 2 / (32 * N) ≤ b ^ 2 / 16 + N * (N - 1) / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e2 : -(1 / (32 * N)) * t ^ 2 = -(t ^ 2 / (32 * N)) := by ring
    rw [e2]; linarith

/-- The mean is at least the median minus a `√N`-sized layer-cake integral. -/
lemma mean_ge_median (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M b : ℝ)
    (hN : 2 ≤ N) (hβ : 0 < β) (hβ1 : β < 1) (hlaw : AdmissibleLaw ν) (htails : LightTails ν)
    (hF : Integrable (freeEnergy N β) (couplingLaw N ν))
    (hM : IsMedian N ν β M) (hb : 0 ≤ b) (hMb : M ≤ b + N / 4) :
    M - Real.exp (b ^ 2 / 16) * Real.sqrt (Real.pi * (32 * N)) ≤
      ∫ h, freeEnergy N β h ∂(couplingLaw N ν) := by
  set μ := couplingLaw N ν
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set D : (Interaction N → ℝ) → ℝ := fun h => max (M - freeEnergy N β h) 0 with hD
  have hDint : Integrable D μ := ((integrable_const M).sub hF).sup (integrable_const 0)
  have hD0 : 0 ≤ᵐ[μ] D := Filter.Eventually.of_forall (fun h => le_max_right _ _)
  have hlc := hDint.integral_eq_integral_meas_lt hD0
  set A := 2 * Real.exp (b ^ 2 / 16)
  set c := 1 / (32 * (N : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  have hgint : Integrable (fun t : ℝ => A * Real.exp (-c * t ^ 2)) (volume.restrict (Set.Ioi 0)) :=
    ((integrable_exp_neg_mul_sq hc0).const_mul A).restrict
  have hbound : ∫ t in Set.Ioi 0, μ.real {a | t < D a} ≤
      ∫ t in Set.Ioi 0, A * Real.exp (-c * t ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => measureReal_nonneg)
    · exact hgint
    · apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro t (ht : 0 < t)
      show μ.real {a | t < D a} ≤ A * Real.exp (-c * t ^ 2)
      have hset : {a | t < D a} = {h | freeEnergy N β h < M - t} := by
        ext h
        simp only [hD, Set.mem_setOf_eq, lt_max_iff]
        constructor
        · rintro (h1 | h1)
          · linarith
          · linarith
        · intro h1; left; linarith
      rw [hset]
      exact lower_tail_bound N ν β M b t hN hβ hβ1 hlaw htails hM hb hMb ht
  rw [integral_const_mul, integral_gaussian_Ioi] at hbound
  have hval : A * (Real.sqrt (Real.pi / c) / 2) =
      Real.exp (b ^ 2 / 16) * Real.sqrt (Real.pi * (32 * N)) := by
    have : Real.pi / c = Real.pi * (32 * N) := by rw [hc]; field_simp
    rw [this]; ring
  rw [hval, ← hlc] at hbound
  have hpt : ∀ h, M - D h ≤ freeEnergy N β h := by
    intro h; simp only [hD]
    have := le_max_left (M - freeEnergy N β h) 0
    linarith
  have hI : Integrable (fun h => M - D h) μ := (integrable_const M).sub hDint
  have := integral_mono hI hF hpt
  rw [integral_sub (integrable_const M) hDint] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  linarith

end TalagrandConc.SKModel.MainAux

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

lemma log_two_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9

/-- The real-variable estimate behind each one-sided tail in the main theorem. -/
lemma tail_exponent (N : ℕ) (β K t : ℝ) (hN : 2 ≤ N) (hβ : 0 < β) (hβ1 : β < 1)
    (hK : 8 ≤ K) (ht : 0 < t) (htN : t < N / K) (ht2 : Real.log 2 < t ^ 2) :
    2 * Real.exp (-(min (K * t * Real.sqrt N) (4 * β * Real.sqrt N * (N - 1)) ^ 2) /
      (32 * β ^ 2 * (N - 1))) ≤ Real.exp (-(t ^ 2)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N - 1 := by linarith
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hb2 : β ^ 2 < 1 := by nlinarith
  have hden : 0 < 32 * β ^ 2 * (N - 1) := by positivity
  suffices h : 2 * t ^ 2 ≤ min (K * t * Real.sqrt N) (4 * β * Real.sqrt N * (N - 1)) ^ 2 /
      (32 * β ^ 2 * (N - 1)) by
    rw [show (2:ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [neg_div]; linarith
  rcases min_cases (K * t * Real.sqrt N) (4 * β * Real.sqrt N * (N - 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, le_div_iff₀ hden]
    have : (K * t * Real.sqrt N) ^ 2 = K ^ 2 * t ^ 2 * N := by rw [mul_pow, mul_pow, hsN]
    rw [this]
    have h1 : β ^ 2 * (N - 1) ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hb2.le hN1.le]
    have hK2 : 64 ≤ K ^ 2 := by nlinarith
    have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  · rw [hmin]
    have : (4 * β * Real.sqrt N * (N - 1)) ^ 2 / (32 * β ^ 2 * (N - 1)) = N * (N - 1) / 2 := by
      rw [mul_pow, mul_pow, mul_pow, hsN]; field_simp; ring
    rw [this]
    have hK0 : 0 < K := by linarith
    have htK : t * K < N := by rwa [lt_div_iff₀ hK0] at htN
    have ht8 : 8 * t ≤ N := by nlinarith
    nlinarith

/-- Pure real-variable part of the median lower bound. -/
lemma alg_lower (N β M m K₁ K₂ : ℝ) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β < 1)
    (hm_lo : K₁⁻¹ * Real.exp (β ^ 2 * N / 4) ≤ m)
    (hA : (2 * Real.log (2 * K₁) + 6 * (2 * Real.log (8 * K₂) + 1) + 3) *
      Real.sqrt (Real.log (2 / (1 - β ^ 2))) * Real.sqrt N < β ^ 2 * N / 4)
    (hcore : 8 ≤ N → 2 * Real.log (16 * K₂ / (1 - β ^ 2)) ≤ N * (N - 1) →
      Real.log (m / 2) - β * Real.sqrt (32 * (N - 1) * Real.log (16 * K₂ / (1 - β ^ 2))) ≤ M) :
    β ^ 2 * N / 4 - (2 * Real.log (2 * K₁) + 6 * (2 * Real.log (8 * K₂) + 1) + 3) *
      Real.sqrt (Real.log (2 / (1 - β ^ 2))) * Real.sqrt N ≤ M := by
  have hb2 : 0 < 1 - β ^ 2 := by nlinarith
  have hb2' : 1 - β ^ 2 ≤ 1 := by nlinarith
  have hΛ : Real.log (16 * K₂ / (1 - β ^ 2)) = Real.log (8 * K₂) + Real.log (2 / (1 - β ^ 2)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [hΛ] at hcore
  set a := Real.log (8 * K₂) with ha
  set b := Real.log (2 * K₁) with hb
  set ℓ := Real.log (2 / (1 - β ^ 2)) with hℓ
  set σ := Real.sqrt ℓ with hσ
  set C := 2 * b + 6 * (2 * a + 1) + 3 with hC
  have ha0 : 0 < a := Real.log_pos (by linarith)
  have hb0 : 0 < b := Real.log_pos (by linarith)
  have hℓ2 : Real.log 2 ≤ ℓ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hb2]; linarith
  have hℓh : 1 / 2 < ℓ := lt_of_lt_of_le log_two_gt_half hℓ2
  have hσsq : σ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσh : 1 / 2 ≤ σ := by nlinarith
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hsN1 : 1 ≤ Real.sqrt N := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hN
  have hE := Real.exp_pos (β ^ 2 * N / 4)
  -- log (m/2) ≥ β²N/4 - b
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hlog : β ^ 2 * N / 4 - b ≤ Real.log (m / 2) := by
    have h1 : Real.exp (β ^ 2 * N / 4) / (2 * K₁) ≤ m / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := hm_lo
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)] at this
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hE.ne' (by positivity), Real.log_exp] at h2
    rw [hb]; linarith
  clear_value C σ ℓ a b
  have hC3 : 3 ≤ C := by rw [hC]; linarith
  have hCa : 6 * (2 * a + 1) ≤ C := by rw [hC]; linarith
  have hsNbig : 4 * C * σ < Real.sqrt N := by
    have hβ2 : β ^ 2 ≤ 1 := by linarith
    have h1 : β ^ 2 * N / 4 ≤ Real.sqrt N ^ 2 / 4 := by
      rw [hsN]; have := mul_le_mul_of_nonneg_right hβ2 (show (0:ℝ) ≤ N by linarith); linarith
    have h2 : C * σ * Real.sqrt N < Real.sqrt N * (Real.sqrt N / 4) := by nlinarith
    have h3 : C * σ < Real.sqrt N / 4 := by
      have : C * σ * Real.sqrt N = Real.sqrt N * (C * σ) := by ring
      rw [this] at h2
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    linarith
  have hNbig : 16 * C ^ 2 * ℓ < N := by
    have h0 : 0 ≤ 4 * C * σ := by positivity
    have := mul_lt_mul'' hsNbig hsNbig h0 h0
    have e : 4 * C * σ * (4 * C * σ) = 16 * C ^ 2 * σ ^ 2 := by ring
    rw [e, hσsq, ← sq, hsN] at this
    exact this
  have hC9 : 9 ≤ C ^ 2 := by
    have := mul_le_mul hC3 hC3 (by norm_num) (by linarith); rw [sq]; linarith
  have h72 := mul_le_mul hC9 hℓh.le (by norm_num) (by positivity : (0:ℝ) ≤ C ^ 2)
  have hN8 : (8 : ℝ) ≤ N := by linarith
  have hrange : 2 * (a + ℓ) ≤ N * (N - 1) := by
    have h1 : (N : ℝ) ≤ N * (N - 1) := by
      have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ N - 1 by linarith)
        (show (0:ℝ) ≤ N by linarith)
      linarith
    have hC6 : 6 ≤ C := by linarith
    have hC2 : 6 * C ≤ C ^ 2 := by
      have := mul_le_mul_of_nonneg_right hC6 (show 0 ≤ C by linarith); rw [sq]; linarith
    have hℓ0 : 0 ≤ ℓ := by linarith
    have p1 := mul_le_mul_of_nonneg_right hC2 hℓ0
    have p2 := mul_le_mul_of_nonneg_right hCa hℓ0
    have p3 := mul_le_mul_of_nonneg_left hℓh.le ha0.le
    linarith
  have hc := hcore hN8 hrange
  -- the square-root term
  have hu : β * Real.sqrt (32 * (N - 1) * (a + ℓ)) ≤ 6 * (2 * a + 1) * σ * Real.sqrt N := by
    have hN1 : (0:ℝ) ≤ N - 1 := by linarith
    rw [← Real.sqrt_sq (show 0 ≤ β by linarith), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq (show 0 ≤ 6 * (2 * a + 1) * σ * Real.sqrt N by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, mul_pow, hσsq, hsN]
    have hb2'' : β ^ 2 ≤ 1 := by linarith
    have hN0 : (0:ℝ) ≤ N := by linarith
    have hℓ0 : (0:ℝ) ≤ ℓ := by linarith
    have hal : 0 ≤ a + ℓ := by linarith
    have e1 : β ^ 2 * (32 * (N - 1) * (a + ℓ)) ≤ 32 * N * (a + ℓ) := by
      have q1 := mul_le_mul_of_nonneg_right hb2'' (mul_nonneg hN1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hal))
      have q2 : (N - 1) * (32 * (a + ℓ)) ≤ N * (32 * (a + ℓ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have e2 : a + ℓ ≤ (2 * a + 1) * ℓ := by
      have := mul_le_mul_of_nonneg_left hℓh.le ha0.le; linarith
    have e3 : 32 * (2 * a + 1) ≤ 6 ^ 2 * (2 * a + 1) ^ 2 := by
      have hx : (1:ℝ) ≤ 2 * a + 1 := by linarith
      nlinarith only [hx]
    calc β ^ 2 * (32 * (N - 1) * (a + ℓ)) ≤ 32 * N * (a + ℓ) := e1
      _ ≤ 32 * N * ((2 * a + 1) * ℓ) := by
          apply mul_le_mul_of_nonneg_left e2; positivity
      _ = (32 * (2 * a + 1)) * (ℓ * N) := by ring
      _ ≤ (6 ^ 2 * (2 * a + 1) ^ 2) * (ℓ * N) := by
          apply mul_le_mul_of_nonneg_right e3; positivity
      _ = (6 * (2 * a + 1)) ^ 2 * ℓ * N := by ring
  have hbσ : b ≤ 2 * b * σ * Real.sqrt N := by
    have h1 : 1 / 2 ≤ σ * Real.sqrt N := by
      have := mul_le_mul hσh hsN1 (by norm_num) hσ0; linarith
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (σ * Real.sqrt N) by linarith) hb0.le
    calc b = b * 1 := by ring
      _ ≤ b * (2 * (σ * Real.sqrt N)) := h2
      _ = 2 * b * σ * Real.sqrt N := by ring
  have : C * σ * Real.sqrt N = 2 * b * σ * Real.sqrt N + 6 * (2 * a + 1) * σ * Real.sqrt N +
      3 * σ * Real.sqrt N := by rw [hC]; ring
  have h3 : 0 ≤ 3 * σ * Real.sqrt N := by positivity
  linarith

/-- Location of every median: within `C σ √N` of `β² N / 4`. -/
lemma median_close (K₁ K₂ : ℝ) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β M : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β < 1) (hlaw : AdmissibleLaw ν) (htails : LightTails ν)
    (hZ : Integrable (partitionFunction N β) (couplingLaw N ν))
    (hm_lo : K₁⁻¹ * Real.exp (β ^ 2 * N / 4) ≤ ∫ h, partitionFunction N β h ∂(couplingLaw N ν))
    (hm_hi : (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ≤ K₁ * Real.exp (β ^ 2 * N / 4))
    (hsm : 8 ≤ N → Integrable (fun h => partitionFunction N β h ^ 2) (couplingLaw N ν) ∧
      (∫ h, partitionFunction N β h ^ 2 ∂(couplingLaw N ν)) ≤
        K₂ / (1 - β ^ 2) * (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ^ 2)
    (hM : IsMedian N ν β M) :
    M ≤ β ^ 2 * N / 4 + Real.log (2 * K₁) ∧
    β ^ 2 * N / 4 - (2 * Real.log (2 * K₁) + 6 * (2 * Real.log (8 * K₂) + 1) + 3) *
      Real.sqrt (Real.log (2 / (1 - β ^ 2))) * Real.sqrt N ≤ M := by
  have hb2 : 0 < 1 - β ^ 2 := by nlinarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · have h1 := median_le_log N ν β M hZ hM
    have hE := Real.exp_pos (β ^ 2 * N / 4)
    have hmpos : 0 < ∫ h, partitionFunction N β h ∂(couplingLaw N ν) := by
      have := integral_mono (integrable_const (1 : ℝ)) hZ (fun h => one_le_partitionFunction N β h)
      simp at this; linarith
    generalize (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) = m at h1 hm_hi hmpos
    have h2 : Real.log (2 * m) ≤ Real.log (2 * K₁ * Real.exp (β ^ 2 * N / 4)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_exp] at h2
    linarith
  · by_cases hA : β ^ 2 * N / 4 ≤ (2 * Real.log (2 * K₁) + 6 * (2 * Real.log (8 * K₂) + 1) + 3) *
        Real.sqrt (Real.log (2 / (1 - β ^ 2))) * Real.sqrt N
    · have := median_nonneg N ν β M hM; linarith
    push Not at hA
    apply alg_lower (N : ℝ) β M _ K₁ K₂ hK₁ hK₂ hNr hβ hβ1 hm_lo hA
    intro hN8r hrange
    have hN8 : 8 ≤ N := by exact_mod_cast hN8r
    have hN2 : 2 ≤ N := by omega
    obtain ⟨hZ2, hq⟩ := hsm hN8
    have hPZ0 := paley_zygmund N ν β hZ hZ2
    have hPZ : (1 - β ^ 2) / (4 * K₂) ≤ (couplingLaw N ν).real
        {h | (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) / 2 ≤ partitionFunction N β h} := by
      have hmpos : 0 < ∫ h, partitionFunction N β h ∂(couplingLaw N ν) := by
        have := integral_mono (integrable_const (1 : ℝ)) hZ (fun h => one_le_partitionFunction N β h)
        simp at this; linarith
      generalize (couplingLaw N ν).real
        {h | (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) / 2 ≤ partitionFunction N β h} = P at hPZ0 ⊢
      have hP0 : 0 ≤ P := by
        by_contra hneg; push Not at hneg
        have : (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ^ 2 ≤ 0 := by
          have hq0 : 0 ≤ ∫ h, partitionFunction N β h ^ 2 ∂(couplingLaw N ν) :=
            integral_nonneg (fun h => sq_nonneg _)
          nlinarith
        nlinarith
      generalize (∫ h, partitionFunction N β h ^ 2 ∂(couplingLaw N ν)) = q at hPZ0 hq
      generalize (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) = m at hPZ0 hq hmpos
      have h1 : m ^ 2 ≤ 4 * (K₂ / (1 - β ^ 2) * m ^ 2) * P :=
        hPZ0.trans (mul_le_mul_of_nonneg_right (by linarith) hP0)
      have hm2 : 0 < m ^ 2 := by positivity
      have e : 4 * (K₂ / (1 - β ^ 2) * m ^ 2) * P * (1 - β ^ 2) = m ^ 2 * (4 * K₂ * P) := by
        have hc : K₂ / (1 - β ^ 2) * (1 - β ^ 2) = K₂ := div_mul_cancel₀ _ hb2.ne'
        calc _ = 4 * (K₂ / (1 - β ^ 2) * (1 - β ^ 2)) * m ^ 2 * P := by ring
          _ = _ := by rw [hc]; ring
      have h2 : m ^ 2 * (1 - β ^ 2) ≤ m ^ 2 * (4 * K₂ * P) := by
        rw [← e]; exact mul_le_mul_of_nonneg_right h1 hb2.le
      have h3 : 1 - β ^ 2 ≤ 4 * K₂ * P := le_of_mul_le_mul_left h2 hm2
      rw [div_le_iff₀ (by positivity)]; linarith
    have hrange' : 2 * Real.log (16 * K₂ / (1 - β ^ 2)) ≤ (N : ℝ) * (N - 1) := hrange
    exact median_lower_core N ν β M K₂ hN2 hβ hβ1 hlaw htails hK₂ hZ hPZ hM hrange'

end TalagrandConc.SKModel.MainAux

namespace TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

lemma sigma_ge_half (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    1 / 2 ≤ Real.sqrt (Real.log (2 / (1 - β ^ 2))) := by
  have hb2 : 0 < 1 - β ^ 2 := by nlinarith
  have hℓ2 : Real.log 2 ≤ Real.log (2 / (1 - β ^ 2)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hb2]; nlinarith
  have hℓh := lt_of_lt_of_le log_two_gt_half hℓ2
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

lemma sqrt_N_ge_one (N : ℝ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt hN

lemma N_large (N β C σ : ℝ) (hN : 1 ≤ N) (hβ1 : β < 1) (hβ : 0 < β) (hC : 3 ≤ C)
    (hσ : 1 / 2 ≤ σ) (hA : C * σ * Real.sqrt N < β ^ 2 * N / 4) : 2 ≤ N := by
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hs1 := sqrt_N_ge_one N hN
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith
  have h1 : β ^ 2 * N / 4 ≤ Real.sqrt N * (Real.sqrt N / 4) := by
    have := mul_le_mul_of_nonneg_right hβ2 (show (0:ℝ) ≤ N by linarith)
    nlinarith only [this, hsN]
  have h2 : C * σ * Real.sqrt N < Real.sqrt N * (Real.sqrt N / 4) := lt_of_lt_of_le hA h1
  have h3 : C * σ < Real.sqrt N / 4 := by
    have : C * σ * Real.sqrt N = Real.sqrt N * (C * σ) := by ring
    rw [this] at h2
    exact lt_of_mul_lt_mul_left h2 (by linarith)
  have h4 : 3 / 2 ≤ C * σ := by
    have := mul_le_mul hC hσ (by norm_num) (by linarith); linarith
  have h5 : 6 < Real.sqrt N := by linarith
  nlinarith only [h5, hsN]

lemma final_lower_alg (N β EF K Cp σ : ℝ) (hN : 1 ≤ N) (hKC : Cp ≤ K) (hσ : 0 ≤ σ)
    (h : β ^ 2 * N / 4 - Cp * σ * Real.sqrt N ≤ EF) :
    -(K / Real.sqrt N) * σ ≤ EF / N - β ^ 2 / 4 := by
  have hs1 := sqrt_N_ge_one N hN
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hN0 : 0 < N := by linarith
  have hs0 : 0 < Real.sqrt N := by linarith
  have e1 : EF / N - β ^ 2 / 4 = (EF - β ^ 2 * N / 4) / N := by field_simp
  have e2 : -(K / Real.sqrt N) * σ = -(K * σ * Real.sqrt N) / N := by
    calc -(K / Real.sqrt N) * σ = -(K * σ * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by
          field_simp
      _ = _ := by rw [hsN]
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hN0.le
  have : Cp * σ * Real.sqrt N ≤ K * σ * Real.sqrt N := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hσ) hs0.le
  linarith

lemma final_upper_alg (N β EF K b : ℝ) (hN : 1 ≤ N) (hbK : b ≤ K)
    (h : EF ≤ β ^ 2 * N / 4 + b) : EF / N - β ^ 2 / 4 ≤ K / N := by
  have hN0 : 0 < N := by linarith
  have e1 : EF / N - β ^ 2 / 4 = (EF - β ^ 2 * N / 4) / N := by field_simp
  rw [e1]
  apply div_le_div_of_nonneg_right _ hN0.le
  linarith

lemma sqrt_pi_bound (N : ℝ) (hN : 0 ≤ N) : Real.sqrt (Real.pi * (32 * N)) ≤ 12 * Real.sqrt N := by
  have h1 : Real.pi * (32 * N) ≤ 144 * N := by
    have := Real.pi_le_four
    nlinarith
  calc Real.sqrt (Real.pi * (32 * N)) ≤ Real.sqrt (144 * N) := Real.sqrt_le_sqrt h1
    _ = 12 * Real.sqrt N := by
      rw [Real.sqrt_mul (by norm_num), show (144:ℝ) = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

theorem main_core :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (ν : MeasureTheory.Measure ℝ)
      [MeasureTheory.IsProbabilityMeasure ν] (β : ℝ),
      1 ≤ N → 0 < β → β < 1 → AdmissibleLaw ν → LightTails ν →
      MeasureTheory.Integrable (freeEnergy N β) (couplingLaw N ν) ∧
      (∀ t : ℝ, 0 < t → t < N / K →
        (couplingLaw N ν {h |
          K * (t + Real.sqrt (Real.log (K / (1 - β ^ 2)))) * Real.sqrt N ≤
            |freeEnergy N β h - β ^ 2 * N / 4|}).toReal ≤
          2 * Real.exp (-(t ^ 2))) ∧
      -(K / Real.sqrt N) * Real.sqrt (Real.log (2 / (1 - β ^ 2))) ≤
        (∫ h, freeEnergy N β h ∂(couplingLaw N ν)) / N - β ^ 2 / 4 ∧
      (∫ h, freeEnergy N β h ∂(couplingLaw N ν)) / N - β ^ 2 / 4 ≤
        K / N := by
  obtain ⟨K₁', hK₁pos, hfm⟩ := first_moment
  obtain ⟨K₂', hK₂pos, hsm⟩ := second_moment
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁, K₁ = max K₁' 1 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂def⟩ : ∃ K₂, K₂ = max K₂' 1 := ⟨_, rfl⟩
  have hK₁ : 1 ≤ K₁ := by rw [hK₁def]; exact le_max_right _ _
  have hK₂ : 1 ≤ K₂ := by rw [hK₂def]; exact le_max_right _ _
  have hK₁' : K₁' ≤ K₁ := by rw [hK₁def]; exact le_max_left _ _
  have hK₂' : K₂' ≤ K₂ := by rw [hK₂def]; exact le_max_left _ _
  obtain ⟨b, hbdef⟩ : ∃ b, b = Real.log (2 * K₁) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * Real.log (2 * K₁) + 6 * (2 * Real.log (8 * K₂) + 1) + 3 :=
    ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; exact Real.log_pos (by linarith)
  have ha0 : 0 < Real.log (8 * K₂) := Real.log_pos (by linarith)
  have hC₀3 : 3 ≤ C₀ := by rw [hC₀]; linarith
  have hC₀b : 2 * b ≤ C₀ := by rw [hC₀, ← hbdef]; linarith
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = C₀ + 24 * Real.exp (b ^ 2 / 16) := ⟨_, rfl⟩
  have hCpC : C₀ ≤ Cp := by rw [hCp]; linarith [Real.exp_pos (b ^ 2 / 16)]
  obtain ⟨K, hKdef⟩ : ∃ K, K = Cp + 8 := ⟨_, rfl⟩
  have hK8 : 8 ≤ K := by rw [hKdef]; linarith
  have hKC : Cp ≤ K := by rw [hKdef]; linarith
  refine ⟨K, by linarith, ?_⟩
  intro N ν _ β hN hβ hβ1 hlaw htails
  obtain ⟨hZ, hm_lo', hm_hi'⟩ := hfm N ν β hN hβ hβ1.le hlaw htails
  have hE := Real.exp_pos (β ^ 2 * N / 4)
  have hm_lo : K₁⁻¹ * Real.exp (β ^ 2 * N / 4) ≤ ∫ h, partitionFunction N β h ∂(couplingLaw N ν) :=
    le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hK₁pos hK₁') hE.le) hm_lo'
  have hm_hi : (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ≤ K₁ * Real.exp (β ^ 2 * N / 4) :=
    le_trans hm_hi' (mul_le_mul_of_nonneg_right hK₁' hE.le)
  have hb2 : 0 < 1 - β ^ 2 := by nlinarith only [hβ, hβ1]
  have hsm' : 8 ≤ N → Integrable (fun h => partitionFunction N β h ^ 2) (couplingLaw N ν) ∧
      (∫ h, partitionFunction N β h ^ 2 ∂(couplingLaw N ν)) ≤
        K₂ / (1 - β ^ 2) * (∫ h, partitionFunction N β h ∂(couplingLaw N ν)) ^ 2 := by
    intro h8
    obtain ⟨_, hZ2, hq⟩ := hsm N ν β h8 hβ hβ1 hlaw htails
    refine ⟨hZ2, hq.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact div_le_div_of_nonneg_right hK₂' hb2.le
  have hF := integrable_freeEnergy N ν β hZ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set σ := Real.sqrt (Real.log (2 / (1 - β ^ 2))) with hσ
  have hσh : 1 / 2 ≤ σ := sigma_ge_half β hβ hβ1
  have hs1 := sqrt_N_ge_one N hNr
  have hclose : ∀ M, IsMedian N ν β M → M ≤ β ^ 2 * N / 4 + b ∧
      β ^ 2 * N / 4 - C₀ * σ * Real.sqrt N ≤ M := by
    intro M hM
    have := median_close K₁ K₂ hK₁ hK₂ N ν β M hN hβ hβ1 hlaw htails hZ hm_lo hm_hi hsm' hM
    rw [← hC₀, ← hbdef] at this
    exact this
  have hbC : b ≤ C₀ * σ * Real.sqrt N := by
    have h1 : 1 / 2 ≤ σ * Real.sqrt N := by
      have := mul_le_mul hσh hs1 (by norm_num) (by linarith); linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₀ by linarith)
    have : C₀ * (σ * Real.sqrt N) = C₀ * σ * Real.sqrt N := by ring
    linarith
  -- mean upper bound
  have hmean_up : (∫ h, freeEnergy N β h ∂(couplingLaw N ν)) ≤ β ^ 2 * N / 4 + b := by
    have h1 := mean_le_log N ν β hZ
    have hmpos : 0 < ∫ h, partitionFunction N β h ∂(couplingLaw N ν) := by
      have := integral_mono (integrable_const (1 : ℝ)) hZ (fun h => one_le_partitionFunction N β h)
      simp at this; linarith
    have h2 := Real.log_le_log hmpos hm_hi
    rw [Real.log_mul (by linarith) hE.ne', Real.log_exp] at h2
    have h3 : Real.log K₁ ≤ b := by
      rw [hbdef]; exact Real.log_le_log (by linarith) (by linarith)
    linarith
  -- mean lower bound
  have hmean_lo : β ^ 2 * N / 4 - Cp * σ * Real.sqrt N ≤
      ∫ h, freeEnergy N β h ∂(couplingLaw N ν) := by
    by_cases hA : β ^ 2 * N / 4 ≤ Cp * σ * Real.sqrt N
    · have : 0 ≤ ∫ h, freeEnergy N β h ∂(couplingLaw N ν) :=
        integral_nonneg (fun h => freeEnergy_nonneg N β h)
      linarith
    push Not at hA
    have hN2r := N_large N β Cp σ hNr hβ1 hβ (by linarith) hσh hA
    have hN2 : 2 ≤ N := by exact_mod_cast hN2r
    obtain ⟨M, hM1, hM2⟩ := exists_median (couplingLaw N ν) (freeEnergy N β)
      (measurable_freeEnergy N β)
    have hM : IsMedian N ν β M := ⟨hM1, hM2⟩
    obtain ⟨hMup, hMlo⟩ := hclose M hM
    have hMb : M ≤ b + N / 4 := by
      have : β ^ 2 * N / 4 ≤ N / 4 := by
        have h' : β ^ 2 ≤ 1 := by nlinarith only [hβ, hβ1]
        have := mul_le_mul_of_nonneg_right h' (show (0:ℝ) ≤ N by linarith); linarith
      linarith
    have hmg := mean_ge_median N ν β M b hN2 hβ hβ1 hlaw htails hF hM hb0.le hMb
    have hpi := sqrt_pi_bound N (by linarith)
    have hE16 := Real.exp_pos (b ^ 2 / 16)
    have h1 : Real.exp (b ^ 2 / 16) * Real.sqrt (Real.pi * (32 * N)) ≤
        24 * Real.exp (b ^ 2 / 16) * σ * Real.sqrt N := by
      have h2 : Real.sqrt (Real.pi * (32 * N)) ≤ 24 * σ * Real.sqrt N := by
        have := mul_le_mul_of_nonneg_right hσh (show 0 ≤ Real.sqrt N by linarith)
        linarith
      have := mul_le_mul_of_nonneg_left h2 hE16.le
      linarith
    rw [hCp] at hA ⊢
    have : (C₀ + 24 * Real.exp (b ^ 2 / 16)) * σ * Real.sqrt N =
        C₀ * σ * Real.sqrt N + 24 * Real.exp (b ^ 2 / 16) * σ * Real.sqrt N := by ring
    linarith
  refine ⟨hF, ?_, final_lower_alg N β _ K Cp σ hNr hKC (by linarith) hmean_lo,
    final_upper_alg N β _ K b hNr (by linarith) hmean_up⟩
  -- tail bound
  intro t ht htN
  rw [← measureReal_def]
  set s := Real.sqrt (Real.log (K / (1 - β ^ 2))) with hs
  have hσs : σ ≤ s := by
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log (div_pos (by norm_num) hb2)
    exact div_le_div_of_nonneg_right (by linarith) hb2.le
  by_cases ht2 : t ^ 2 ≤ Real.log 2
  · have h1 : (couplingLaw N ν).real {h | K * (t + s) * Real.sqrt N ≤
        |freeEnergy N β h - β ^ 2 * N / 4|} ≤ 1 := measureReal_le_one
    have h2 : Real.exp (-Real.log 2) ≤ Real.exp (-(t ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h2
    linarith
  push Not at ht2
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by omega
    rw [hN1] at htN
    simp only [Nat.cast_one] at htN
    have ht1 : t < 1 / 8 := lt_of_lt_of_le htN (by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have : t ^ 2 < 1 / 64 := by nlinarith only [ht, ht1]
    linarith [log_two_gt_half]
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  obtain ⟨M, hM1, hM2⟩ := exists_median (couplingLaw N ν) (freeEnergy N β)
    (measurable_freeEnergy N β)
  have hM : IsMedian N ν β M := ⟨hM1, hM2⟩
  obtain ⟨hMup, hMlo⟩ := hclose M hM
  have hKs : C₀ * σ * Real.sqrt N ≤ K * s * Real.sqrt N := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul (by linarith) hσs (by linarith) (by linarith)
  set u := K * t * Real.sqrt N with hu
  set umax := 4 * β * Real.sqrt N * (N - 1) with humax
  set w := min u umax with hw
  have hu0 : 0 < u := by positivity
  have humax0 : 0 < umax := by
    have : (0:ℝ) < N - 1 := by linarith
    positivity
  have hw0 : 0 < w := lt_min hu0 humax0
  have hwu : w ≤ u := min_le_left _ _
  have hwm : w ≤ umax := min_le_right _ _
  have hexp := tail_exponent N β K t hN2 hβ hβ1 hK8 ht htN ht2
  rw [← hu, ← humax, ← hw] at hexp
  have hmd := median_deviation N ν β M w hN2 hβ hlaw htails hM hw0 hwm
  rw [← measureReal_def, ← measureReal_def] at hmd
  have hsub : {h | K * (t + s) * Real.sqrt N ≤ |freeEnergy N β h - β ^ 2 * N / 4|} ⊆
      {h | M + w ≤ freeEnergy N β h} ∪ {h | freeEnergy N β h ≤ M - w} := by
    intro h hh
    simp only [Set.mem_setOf_eq, Set.mem_union] at hh ⊢
    have e : K * (t + s) * Real.sqrt N = u + K * s * Real.sqrt N := by rw [hu]; ring
    rw [e] at hh
    rcases le_abs'.mp hh with h1 | h1
    · right; linarith
    · left; linarith
  calc (couplingLaw N ν).real {h | K * (t + s) * Real.sqrt N ≤ |freeEnergy N β h - β ^ 2 * N / 4|}
      ≤ (couplingLaw N ν).real ({h | M + w ≤ freeEnergy N β h} ∪
          {h | freeEnergy N β h ≤ M - w}) := measureReal_mono hsub
    _ ≤ (couplingLaw N ν).real {h | M + w ≤ freeEnergy N β h} +
          (couplingLaw N ν).real {h | freeEnergy N β h ≤ M - w} := measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2)) + Real.exp (-(t ^ 2)) := add_le_add (hmd.1.trans hexp) (hmd.2.trans hexp)
    _ = 2 * Real.exp (-(t ^ 2)) := by ring

end TalagrandConc.SKModel.MainAux

open TalagrandConc.SKModel

theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (ν : MeasureTheory.Measure ℝ)
      [MeasureTheory.IsProbabilityMeasure ν] (β : ℝ),
      1 ≤ N → 0 < β → β < 1 → AdmissibleLaw ν → LightTails ν →
      MeasureTheory.Integrable (freeEnergy N β) (couplingLaw N ν) ∧
      (∀ t : ℝ, 0 < t → t < N / K →
        (couplingLaw N ν {h |
          K * (t + Real.sqrt (Real.log (K / (1 - β ^ 2)))) * Real.sqrt N ≤
            |freeEnergy N β h - β ^ 2 * N / 4|}).toReal ≤
          2 * Real.exp (-(t ^ 2))) ∧
      -(K / Real.sqrt N) * Real.sqrt (Real.log (2 / (1 - β ^ 2))) ≤
        (∫ h, freeEnergy N β h ∂(couplingLaw N ν)) / N - β ^ 2 / 4 ∧
      (∫ h, freeEnergy N β h ∂(couplingLaw N ν)) / N - β ^ 2 / 4 ≤
        K / N :=
  TalagrandConc.SKModel.MainAux.main_core
