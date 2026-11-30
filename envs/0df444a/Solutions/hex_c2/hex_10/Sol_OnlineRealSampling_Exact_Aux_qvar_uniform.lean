-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.qvar_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:17:28.778137+00:00
-- url     : https://prove2.me/submissions/47693237-7106-49b1-b52e-8adaee8574b8

import Mathlib
import Definitions.hex_64.hex_39.Def_OnlineRealSampling_Exact_Oracle

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F4

instance fairBit_prob : IsProbabilityMeasure fairBit := ⟨by
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

noncomputable def F2_term (ω : ℕ → Bool) (n : ℕ) : ℝ := bitReal (ω n) / 2 ^ (n + 1)

def F2_shift (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (n + 1)

lemma F2_term_eq (ω : ℕ → Bool) (n : ℕ) :
    F2_term ω n = if ω n then (1/2 : ℝ) ^ (n + 1) else 0 := by
  unfold F2_term bitReal; split_ifs <;> simp [div_eq_mul_inv]

lemma F2_term_nonneg (ω : ℕ → Bool) (n : ℕ) : 0 ≤ F2_term ω n := by
  rw [F2_term_eq]; split_ifs <;> positivity

lemma F2_term_le (ω : ℕ → Bool) (n : ℕ) : F2_term ω n ≤ (1/2 : ℝ) ^ (n + 1) := by
  rw [F2_term_eq]; split_ifs
  · exact le_rfl
  · positivity

lemma F2_geom_eq : (fun n : ℕ => (1/2 : ℝ) ^ (n + 1)) = fun n => (1/2) * (1/2 : ℝ) ^ n := by
  funext n; ring

lemma F2_geom_summable : Summable (fun n : ℕ => (1/2 : ℝ) ^ (n + 1)) := by
  rw [F2_geom_eq]; exact summable_geometric_two.mul_left _

lemma F2_geom_tsum : ∑' n : ℕ, (1/2 : ℝ) ^ (n + 1) = 1 := by
  rw [F2_geom_eq, tsum_mul_left, tsum_geometric_two]; norm_num

lemma F2_summable (ω : ℕ → Bool) : Summable (F2_term ω) :=
  Summable.of_nonneg_of_le (F2_term_nonneg ω) (F2_term_le ω) F2_geom_summable

lemma cf_eq (ω : ℕ → Bool) : coinFraction ω = ∑' n, F2_term ω n := rfl

lemma U_nonneg (ω : ℕ → Bool) : 0 ≤ coinFraction ω := tsum_nonneg (F2_term_nonneg ω)

lemma U_le_one (ω : ℕ → Bool) : coinFraction ω ≤ 1 :=
  (Summable.tsum_le_tsum (F2_term_le ω) (F2_summable ω) F2_geom_summable).trans_eq F2_geom_tsum

lemma U_measurable : Measurable coinFraction := by
  rw [show coinFraction = fun ω => ∑' n, F2_term ω n from rfl]
  refine Measurable.tsum (fun n => ?_)
  have : (fun ω : ℕ → Bool => F2_term ω n) =
      (fun b : Bool => bitReal b / 2 ^ (n + 1)) ∘ (fun ω : ℕ → Bool => ω n) := by
    funext ω; rfl
  rw [this]
  exact (measurable_of_countable _).comp (measurable_pi_apply n)

lemma F2_shift_measurable : Measurable F2_shift :=
  measurable_pi_lambda _ (fun n => measurable_pi_apply (n + 1))

lemma U_rec (ω : ℕ → Bool) :
    coinFraction ω = ((if ω 0 then 1 else 0) + coinFraction (F2_shift ω)) / 2 := by
  rw [cf_eq, cf_eq, (F2_summable ω).tsum_eq_zero_add]
  have h : ∀ n, F2_term ω (n + 1) = (1/2) * F2_term (F2_shift ω) n := by
    intro n; rw [F2_term_eq, F2_term_eq]; unfold F2_shift; split_ifs <;> ring
  simp_rw [h]
  rw [tsum_mul_left, F2_term_eq]
  cases ω 0 <;> simp <;> ring

lemma F2_meas_bit (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω 0 = b} :=
  measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

lemma fairBit_singleton (b : Bool) : fairBit {b} = 2⁻¹ := by
  cases b <;> simp [fairBit]

lemma F2_cyl (b : Bool) (E : Set (ℕ → Bool)) (hE : MeasurableSet E) :
    coinMeasure ({ω | ω 0 = b} ∩ F2_shift ⁻¹' E) = 2⁻¹ * coinMeasure E := by
  set ν : Measure (ℕ → Bool) := (2 : ENNReal) • (coinMeasure.restrict {ω | ω 0 = b}).map F2_shift
    with hν
  have key : ν = coinMeasure := by
    unfold coinMeasure
    refine Measure.eq_infinitePi (fun _ => fairBit) (fun s t ht => ?_)
    let t' : ℕ → Set Bool := fun i => match i with
      | 0 => {b}
      | j + 1 => t j
    have hset : F2_shift ⁻¹' (Set.pi (↑s) t) ∩ {ω | ω 0 = b} =
        Set.pi (↑(insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩))) t' := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.coe_insert,
        Finset.coe_map, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq,
        F2_shift]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases hi with rfl | ⟨j, hj, rfl⟩
        · simp [t', h2]
        · exact h1 j hj
      · intro h
        refine ⟨fun j hj => h (j + 1) (Or.inr ⟨j, hj, rfl⟩), ?_⟩
        have := h 0 (Or.inl rfl)
        simpa [t'] using this
    rw [hν, Measure.smul_apply, Measure.map_apply F2_shift_measurable
      (MeasurableSet.pi (Set.to_countable _) (fun i _ => ht i)),
      Measure.restrict_apply (F2_shift_measurable
        (MeasurableSet.pi (Set.to_countable _) (fun i _ => ht i))), hset,
      coinMeasure, Measure.infinitePi_pi (fun _ => fairBit) (fun i _ => MeasurableSet.of_discrete)]
    have h0 : (0 : ℕ) ∉ s.map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    rw [Finset.prod_insert h0, Finset.prod_map]
    simp only [t', Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    rw [fairBit_singleton, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hE' : coinMeasure E = 2 * coinMeasure (F2_shift ⁻¹' E ∩ {ω | ω 0 = b}) := by
    conv_lhs => rw [← key]
    rw [hν, Measure.smul_apply, Measure.map_apply F2_shift_measurable hE,
      Measure.restrict_apply (F2_shift_measurable hE), smul_eq_mul]
  rw [hE', Set.inter_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul]

noncomputable def F2_F (t : ℝ) : ℝ := (coinMeasure {ω | coinFraction ω < t}).toReal

lemma F2_meas_lt (t : ℝ) : MeasurableSet {ω : ℕ → Bool | coinFraction ω < t} :=
  measurableSet_lt U_measurable measurable_const

lemma F2_F_rec (t : ℝ) : F2_F t = F2_F (2 * t) / 2 + F2_F (2 * t - 1) / 2 := by
  have hset : {ω : ℕ → Bool | coinFraction ω < t} =
      ({ω | ω 0 = false} ∩ F2_shift ⁻¹' {ω | coinFraction ω < 2 * t}) ∪
        ({ω | ω 0 = true} ∩ F2_shift ⁻¹' {ω | coinFraction ω < 2 * t - 1}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
    rw [U_rec ω]
    cases ω 0 <;> simp <;> constructor <;> intro h <;> linarith
  have hdisj : Disjoint ({ω : ℕ → Bool | ω 0 = false} ∩ F2_shift ⁻¹' {ω | coinFraction ω < 2 * t})
      ({ω | ω 0 = true} ∩ F2_shift ⁻¹' {ω | coinFraction ω < 2 * t - 1}) := by
    rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    simp only [Set.mem_setOf_eq] at h1 h2
    rw [h1] at h2; exact Bool.false_ne_true h2
  unfold F2_F
  rw [hset, measure_union hdisj
    ((F2_meas_bit true).inter
      (F2_shift_measurable (F2_meas_lt _))),
    F2_cyl false _ (F2_meas_lt _), F2_cyl true _ (F2_meas_lt _),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

lemma F2_F_of_nonpos {t : ℝ} (ht : t ≤ 0) : F2_F t = 0 := by
  unfold F2_F
  have : {ω : ℕ → Bool | coinFraction ω < t} = ∅ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact ht.trans (U_nonneg ω)
  rw [this]; simp

lemma F2_F_of_gt {t : ℝ} (ht : 1 < t) : F2_F t = 1 := by
  unfold F2_F
  have : {ω : ℕ → Bool | coinFraction ω < t} = Set.univ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact (U_le_one ω).trans_lt ht
  rw [this]; simp

lemma F2_F_nonneg (t : ℝ) : 0 ≤ F2_F t := ENNReal.toReal_nonneg

lemma F2_F_le_one (t : ℝ) : F2_F t ≤ 1 := by
  unfold F2_F
  have := prob_le_one (μ := coinMeasure) (s := {ω : ℕ → Bool | coinFraction ω < t})
  have h2 : (coinMeasure {ω : ℕ → Bool | coinFraction ω < t}).toReal ≤ (1 : ENNReal).toReal :=
    ENNReal.toReal_mono (by norm_num) this
  simpa using h2

noncomputable def F2_clamp (t : ℝ) : ℝ := max 0 (min t 1)

lemma F2_clamp_rec (t : ℝ) : F2_clamp t = F2_clamp (2 * t) / 2 + F2_clamp (2 * t - 1) / 2 := by
  unfold F2_clamp
  simp only [min_def, max_def]
  split_ifs <;> linarith

noncomputable def F2_G (t : ℝ) : ℝ := F2_F t - F2_clamp t

lemma F2_G_rec (t : ℝ) : F2_G t = F2_G (2 * t) / 2 + F2_G (2 * t - 1) / 2 := by
  unfold F2_G; rw [F2_F_rec t, F2_clamp_rec t]; ring

lemma F2_G_of_nonpos {t : ℝ} (ht : t ≤ 0) : F2_G t = 0 := by
  unfold F2_G F2_clamp; rw [F2_F_of_nonpos ht]
  simp only [min_def, max_def]; split_ifs <;> linarith

lemma F2_G_of_gt {t : ℝ} (ht : 1 < t) : F2_G t = 0 := by
  unfold F2_G F2_clamp; rw [F2_F_of_gt ht]
  simp only [min_def, max_def]; split_ifs <;> linarith

lemma F2_G_abs_le (t : ℝ) : |F2_G t| ≤ 1 := by
  unfold F2_G F2_clamp
  have h1 := F2_F_nonneg t
  have h2 := F2_F_le_one t
  rw [abs_le]
  simp only [min_def, max_def]
  constructor <;> split_ifs <;> linarith

lemma F2_G_bound (n : ℕ) : ∀ t, |F2_G t| ≤ (1/2 : ℝ) ^ n := by
  induction n with
  | zero => intro t; simpa using F2_G_abs_le t
  | succ n ih =>
    intro t
    rcases le_or_gt t 0 with h0 | h0
    · rw [F2_G_of_nonpos h0]; simp
    rcases le_or_gt t 1 with h1 | h1
    · rcases le_or_gt t (1/2) with h2 | h2
      · rw [F2_G_rec t, F2_G_of_nonpos (by linarith : 2 * t - 1 ≤ 0)]
        have := ih (2 * t)
        rw [pow_succ]
        calc |F2_G (2 * t) / 2 + 0 / 2| = |F2_G (2 * t)| / 2 := by
              rw [zero_div, add_zero, abs_div]; norm_num
          _ ≤ (1/2) ^ n / 2 := by linarith
          _ = (1/2) ^ n * (1/2) := by ring
      · rw [F2_G_rec t, F2_G_of_gt (by linarith : 1 < 2 * t)]
        have := ih (2 * t - 1)
        rw [pow_succ]
        calc |0 / 2 + F2_G (2 * t - 1) / 2| = |F2_G (2 * t - 1)| / 2 := by
              rw [zero_div, zero_add, abs_div]; norm_num
          _ ≤ (1/2) ^ n / 2 := by linarith
          _ = (1/2) ^ n * (1/2) := by ring
    · rw [F2_G_of_gt h1]; simp

lemma F2_G_eq_zero (t : ℝ) : F2_G t = 0 := by
  by_contra h
  have hpos : 0 < |F2_G t| := abs_pos.mpr h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1/2 : ℝ) < 1)
  exact absurd (F2_G_bound n t) (not_le.mpr hn)

/-- The law of `coinFraction` below `t`, for every real `t`. -/
lemma U_lt (t : ℝ) : coinMeasure {ω | coinFraction ω < t} = ENNReal.ofReal (F2_clamp t) := by
  have h := F2_G_eq_zero t
  unfold F2_G at h
  rw [sub_eq_zero] at h
  unfold F2_F at h
  conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top coinMeasure {ω | coinFraction ω < t})]
  rw [h]


lemma clamp_nonneg (t : ℝ) : 0 ≤ F2_clamp t := le_max_left _ _

lemma clamp_sum (s : ℝ) (M : ℕ) :
    ∑ z ∈ Finset.range M, F2_clamp (s - z) = max 0 (min s M) := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]; simp only [min_def, max_def]; split_ifs <;> linarith
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold F2_clamp
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

lemma uniformNat_univ (M : ℕ) (hM : 1 ≤ M) : uniformNat M Set.univ = 1 := by
  simp only [uniformNat, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
    measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show M ≠ 0 by omega)) (by simp)

lemma qvar_meas (M : ℕ) : Measurable (fun p : ℕ × (ℕ → Bool) => Qvar M p.1 p.2) := by
  unfold Qvar
  exact (((measurable_of_countable (fun z : ℕ => (z : ℝ))).comp measurable_fst).add
    (U_measurable.comp measurable_snd)).div_const _

lemma step_lt (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    stepMeasure M {p | Qvar M p.1 p.2 < t} = ENNReal.ofReal (F2_clamp t) := by
  have hS : MeasurableSet {p : ℕ × (ℕ → Bool) | Qvar M p.1 p.2 < t} :=
    measurableSet_lt (qvar_meas M) measurable_const
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [stepMeasure, Measure.prod_apply hS, uniformNat, lintegral_smul_measure,
    lintegral_finset_sum_measure]
  have hz : ∀ z : ℕ, coinMeasure (Prod.mk z ⁻¹' {p : ℕ × (ℕ → Bool) | Qvar M p.1 p.2 < t}) =
      ENNReal.ofReal (F2_clamp (M * t - z)) := by
    intro z
    rw [← U_lt]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Qvar]
    rw [div_lt_iff₀ hMpos]
    constructor <;> intro h <;> linarith
  simp only [lintegral_dirac, hz]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => clamp_nonneg _), clamp_sum]
  have : max 0 (min (M * t) (M : ℝ)) = M * F2_clamp t := by
    unfold F2_clamp
    rw [mul_max_of_nonneg _ _ hMpos.le, mul_min_of_nonneg _ _ hMpos.le, mul_zero, mul_one]
  rw [this, ENNReal.ofReal_mul hMpos.le, ENNReal.ofReal_natCast, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hMpos.ne') (by simp), one_mul]

lemma vol_lt (t : ℝ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iio t) = ENNReal.ofReal (F2_clamp t) := by
  rw [Measure.restrict_apply measurableSet_Iio]
  unfold F2_clamp
  rcases le_or_gt t 0 with h0 | h0
  · have : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]; intro h1 h2; linarith
    rw [this, max_eq_left (by simp only [min_def]; split_ifs <;> linarith)]; simp
  rcases le_or_gt t 1 with h1 | h1
  · have : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 t := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [this, Real.volume_Ico, min_eq_left h1, max_eq_right h0.le, sub_zero]
  · have : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨a, b⟩; exact ⟨by linarith, a, b⟩
    rw [this, Real.volume_Icc, min_eq_right h1.le, max_eq_right zero_le_one, sub_zero]

theorem qvar_uniform' (M : ℕ) (hM : 1 ≤ M) (A : Set ℝ) (hA : MeasurableSet A) :
    stepMeasure M {p | Qvar M p.1 p.2 ∈ A} = volume (A ∩ Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (uniformNat M) := ⟨uniformNat_univ M hM⟩
  have : IsProbabilityMeasure (stepMeasure M) := by unfold stepMeasure; infer_instance
  set ν := (stepMeasure M).map (fun p : ℕ × (ℕ → Bool) => Qvar M p.1 p.2) with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (qvar_meas M).aemeasurable
  have hIio : ∀ t, ν (Set.Iio t) = ENNReal.ofReal (F2_clamp t) := by
    intro t
    rw [hν, Measure.map_apply (qvar_meas M) measurableSet_Iio]
    exact step_lt M hM t
  have heq : ν = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    refine Measure.ext_of_Ico ν _ (fun a b hab => ?_)
    have hd : Set.Ico a b = Set.Iio b \ Set.Iio a := by
      ext x; simp only [Set.mem_Ico, Set.mem_diff, Set.mem_Iio, not_lt]; tauto
    have hsub : Set.Iio a ⊆ Set.Iio b := Set.Iio_subset_Iio hab.le
    rw [hd, measure_diff hsub measurableSet_Iio.nullMeasurableSet (by rw [hIio]; simp),
      measure_diff hsub measurableSet_Iio.nullMeasurableSet (by rw [vol_lt]; simp),
      hIio, hIio, vol_lt, vol_lt]
  have := congrArg (fun m : Measure ℝ => m A) heq
  rw [hν, Measure.map_apply (qvar_meas M) hA, Measure.restrict_apply hA] at this
  exact this

end OnlineRealSampling.Exact.F4

open OnlineRealSampling.Exact

theorem solution (M : ℕ) (hM : 1 ≤ M) (A : Set ℝ) (hA : MeasurableSet A) :
    stepMeasure M {p | Qvar M p.1 p.2 ∈ A} = volume (A ∩ Set.Icc (0 : ℝ) 1) :=
  OnlineRealSampling.Exact.F4.qvar_uniform' M hM A hA
