-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.order_statistic_confidence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:11:26.961858+00:00
-- url     : https://prove2.me/submissions/56eec47a-5482-4d42-8707-e860b6154f0f

import Mathlib
open MeasureTheory

namespace OSCaux

variable {Ω : Type*} [MeasurableSpace Ω]

lemma factor_integral (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → Prop) [DecidablePred P]
    (hS : MeasurableSet {x | P x}) (c : ℝ) :
    ∫ x, (if P x then c else 1) ∂ν = 1 + (c - 1) * ν.real {x | P x} := by
  have h : (fun x => (if P x then c else (1:ℝ))) =
      fun x => 1 + (c - 1) * {x | P x}.indicator (fun _ => (1:ℝ)) x := by
    funext x; by_cases hx : P x <;> simp [hx]
  rw [h, integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator hS).const_mul _),
    integral_const_mul, integral_indicator hS]
  simp

omit [MeasurableSpace Ω] in
lemma prod_eq_pow {N : ℕ} (P : Ω → Prop) [DecidablePred P] (c : ℝ) (ω : Fin N → Ω) :
    ∏ j, (if P (ω j) then c else 1) = c ^ (Finset.univ.filter (fun j => P (ω j))).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma markov_tail (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → Prop) [DecidablePred P]
    (hS : MeasurableSet {x | P x}) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) (ε : ℝ) :
    ε * (Measure.pi (fun _ : Fin N => ν)).real
      {ω | ε ≤ c ^ (Finset.univ.filter (fun j => P (ω j))).card} ≤
      (1 + (c - 1) * ν.real {x | P x}) ^ N := by
  have hm : Measurable (fun ω : Fin N → Ω => ∏ j, (if P (ω j) then c else 1)) := by
    apply Finset.measurable_prod
    intro j _
    exact Measurable.ite (show MeasurableSet {ω : Fin N → Ω | P (ω j)} from
      measurable_pi_apply j hS) measurable_const measurable_const
  have hb : ∀ ω : Fin N → Ω, ‖∏ j, (if P (ω j) then c else (1:ℝ))‖ ≤ (max c 1) ^ N := by
    intro ω
    rw [norm_prod]
    calc ∏ j, ‖(if P (ω j) then c else (1:ℝ))‖ ≤ ∏ _j : Fin N, max c 1 := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro j _
          split_ifs
          · rw [Real.norm_of_nonneg hc]; exact le_max_left _ _
          · simp
      _ = _ := by simp
  have hint : Integrable (fun ω : Fin N → Ω => ∏ j, (if P (ω j) then c else 1))
      (Measure.pi (fun _ : Fin N => ν)) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have hnn : 0 ≤ᵐ[Measure.pi (fun _ : Fin N => ν)]
      (fun ω : Fin N → Ω => ∏ j, (if P (ω j) then c else 1)) := by
    refine Filter.Eventually.of_forall (fun ω => ?_)
    apply Finset.prod_nonneg; intro j _; split_ifs <;> linarith
  have := mul_meas_ge_le_integral_of_nonneg hnn hint ε
  rw [integral_fintype_prod_eq_pow (fun x => if P x then c else (1:ℝ)), factor_integral ν P hS,
    Fintype.card_fin] at this
  simpa only [prod_eq_pow] using this

lemma exp_pow_two (k : ℕ) : (2:ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

lemma exp_pow_half (k : ℕ) : (1/2:ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
  rw [Real.exp_neg, ← exp_pow_two, one_div, inv_pow]

end OSCaux

open OSCaux in
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν]
    (T : Ω → EReal) (hT : Measurable T) (s : ℝ) (N r : ℕ)
    (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hrlo : (N : ℝ) * Real.exp (-s) / 2 ≤ r) (hrhi : (r : ℝ) < N * Real.exp (-s) / 2 + 1)
    (a b : EReal)
    (ha : ENNReal.ofReal (Real.exp (-s)) ≤ ν {x | a ≤ T x})
    (hb : ν {x | b < T x} ≤ ENNReal.ofReal (Real.exp (-s) / 4)) :
    MeasurableSet {ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r} ∧
    ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * Real.exp (-s) / 12)) ≤
      MeasureTheory.Measure.pi (fun _ : Fin N => ν)
        {ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
          (Finset.univ.filter (fun j => b < T (ω j))).card < r} := by
  set μ := MeasureTheory.Measure.pi (fun _ : Fin N => ν) with hμ
  have hA : MeasurableSet {x | a ≤ T x} := measurableSet_le measurable_const hT
  have hB : MeasurableSet {x | b < T x} := measurableSet_lt measurable_const hT
  have hmA : Measurable (fun ω : Fin N → Ω => (Finset.univ.filter fun j => a ≤ T (ω j)).card) := by
    simp_rw [Finset.card_filter]
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (measurableSet_le measurable_const (hT.comp (measurable_pi_apply j))) measurable_const measurable_const
  have hmB : Measurable (fun ω : Fin N → Ω => (Finset.univ.filter fun j => b < T (ω j)).card) := by
    simp_rw [Finset.card_filter]
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (measurableSet_lt measurable_const (hT.comp (measurable_pi_apply j))) measurable_const measurable_const
  have hE : MeasurableSet {ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r} :=
    (measurableSet_le measurable_const hmA).inter (measurableSet_lt hmB measurable_const)
  refine ⟨hE, ?_⟩
  -- probabilities of single events
  set p := ν.real {x | a ≤ T x} with hp
  set q := ν.real {x | b < T x} with hq
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hp_lo : Real.exp (-s) ≤ p := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) ha
    rwa [ENNReal.toReal_ofReal hes.le] at this
  have hp1 : p ≤ 1 := by
    have := measureReal_mono (μ := ν) (Set.subset_univ {x | a ≤ T x})
    rwa [probReal_univ] at this
  have hq_hi : q ≤ Real.exp (-s) / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set μ0 := (N : ℝ) * Real.exp (-s) with hμ0
  have hμ0nn : 0 ≤ μ0 := by positivity
  have hN0 : (0:ℝ) ≤ N := by positivity
  -- lower tail
  have hL : μ.real {ω | (Finset.univ.filter fun j => a ≤ T (ω j)).card < r} ≤
      Real.exp (-μ0 / 12) := by
    have hm := markov_tail ν (fun x => a ≤ T x) hA (c := 1/2) (by norm_num) N ((1/2:ℝ) ^ (r - 1))
    have hsub : {ω : Fin N → Ω | (Finset.univ.filter fun j => a ≤ T (ω j)).card < r} ⊆
        {ω | (1/2:ℝ) ^ (r - 1) ≤ (1/2) ^ (Finset.univ.filter fun j => a ≤ T (ω j)).card} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 := measureReal_mono (μ := μ) hsub
    have hpos : 0 < (1/2:ℝ) ^ (r - 1) := by positivity
    have hX : (1 + (1/2 - 1) * p) ^ N ≤ Real.exp (-(N * p / 2)) := by
      have hb1 : 1 + (1/2 - 1) * p ≤ Real.exp (-(p / 2)) := by
        have := Real.add_one_le_exp (-(p/2)); linarith
      calc (1 + (1/2 - 1) * p) ^ N ≤ Real.exp (-(p / 2)) ^ N :=
            pow_le_pow_left₀ (by linarith) hb1 N
        _ = Real.exp (-(N * p / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [Nat.cast_sub hr1]; ring
    have hkey : -(N * p / 2) ≤ -((r - 1 : ℕ) * Real.log 2) + -μ0 / 12 := by
      rw [hcast]
      have h1' : μ0 ≤ N * p := by rw [hμ0]; exact mul_le_mul_of_nonneg_left hp_lo hN0
      have h2' : ((r:ℝ) - 1) * Real.log 2 ≤ μ0 / 2 * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
      nlinarith
    have hY : (1 + (1/2 - 1) * p) ^ N ≤ (1/2:ℝ) ^ (r - 1) * Real.exp (-μ0 / 12) := by
      rw [exp_pow_half, ← Real.exp_add]
      exact hX.trans (Real.exp_le_exp.mpr hkey)
    have := le_trans hm hY
    have h3 := le_of_mul_le_mul_left this hpos
    exact h1.trans h3
  -- upper tail
  have hU : μ.real {ω | r ≤ (Finset.univ.filter fun j => b < T (ω j)).card} ≤
      Real.exp (-μ0 / 12) := by
    have hm := markov_tail ν (fun x => b < T x) hB (c := 2) (by norm_num) N ((2:ℝ) ^ r)
    have hsub : {ω : Fin N → Ω | r ≤ (Finset.univ.filter fun j => b < T (ω j)).card} ⊆
        {ω | (2:ℝ) ^ r ≤ 2 ^ (Finset.univ.filter fun j => b < T (ω j)).card} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact pow_le_pow_right₀ (by norm_num) hω
    have h1 := measureReal_mono (μ := μ) hsub
    have hpos : 0 < (2:ℝ) ^ r := by positivity
    have hX : (1 + (2 - 1) * q) ^ N ≤ Real.exp (N * q) := by
      have hb1 : 1 + (2 - 1) * q ≤ Real.exp q := by
        have := Real.add_one_le_exp q; linarith
      calc (1 + (2 - 1) * q) ^ N ≤ Real.exp q ^ N := pow_le_pow_left₀ (by linarith) hb1 N
        _ = Real.exp (N * q) := by rw [← Real.exp_nat_mul]
    have hkey : (N:ℝ) * q ≤ r * Real.log 2 + -μ0 / 12 := by
      have h1' : (N:ℝ) * q ≤ μ0 / 4 := by
        rw [hμ0]; nlinarith [mul_le_mul_of_nonneg_left hq_hi hN0]
      have h2' : μ0 / 2 * Real.log 2 ≤ r * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
      nlinarith
    have hY : (1 + (2 - 1) * q) ^ N ≤ (2:ℝ) ^ r * Real.exp (-μ0 / 12) := by
      rw [exp_pow_two, ← Real.exp_add]
      exact hX.trans (Real.exp_le_exp.mpr hkey)
    have := le_trans hm hY
    have h3 := le_of_mul_le_mul_left this hpos
    exact h1.trans h3
  -- combine
  have hcov : (Set.univ : Set (Fin N → Ω)) ⊆
      ({ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r} ∪
       {ω | (Finset.univ.filter fun j => a ≤ T (ω j)).card < r}) ∪
       {ω | r ≤ (Finset.univ.filter fun j => b < T (ω j)).card} := by
    intro ω _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have h1 := measureReal_mono (μ := μ) hcov
  have h2 := measureReal_union_le (μ := μ)
    ({ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r} ∪
       {ω | (Finset.univ.filter fun j => a ≤ T (ω j)).card < r})
       {ω | r ≤ (Finset.univ.filter fun j => b < T (ω j)).card}
  have h3 := measureReal_union_le (μ := μ)
    {ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r}
       {ω | (Finset.univ.filter fun j => a ≤ T (ω j)).card < r}
  have huniv : μ.real Set.univ = 1 := by simp
  apply ENNReal.ofReal_le_of_le_toReal
  rw [← measureReal_def]
  have : -(N : ℝ) * Real.exp (-s) / 12 = -μ0 / 12 := by rw [hμ0]; ring
  rw [this]
  linarith
