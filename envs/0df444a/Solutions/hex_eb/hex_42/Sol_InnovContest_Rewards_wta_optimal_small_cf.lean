-- Prove2me | solution 1 for InnovContest.Rewards.wta_optimal_small_cf
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-21T13:15:19.711329+00:00
-- url     : https://prove2.me/submissions/df270b6d-55ee-48f8-9663-76b880ad342a

import Mathlib
import Definitions.hex_3f.hex_b2.Def_InnovContest_Rewards_Model

open MeasureTheory Set

namespace InnovContest.Rewards

theorem amin_mem_Icc (M : AbilityModel) (r : ℕ → ℝ) (cp : ℝ) :
    amin M r cp ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold amin
  split_ifs with h
  · constructor
    · exact le_csInf h (fun x hx => hx.1.1)
    · obtain ⟨x, hx⟩ := h
      exact (csInf_le ⟨0, fun y hy => hy.1.1⟩ hx).trans hx.1.2
  · exact ⟨zero_le_one, le_rfl⟩

theorem abilityLaw_apply (M : AbilityModel) {s : Set ℝ} (hs : MeasurableSet s) :
    abilityLaw M s = ∫⁻ y in s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (M.f y) := by
  unfold abilityLaw
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem integrableOn_f (M : AbilityModel) : IntegrableOn M.f (Icc (0 : ℝ) 1) :=
  M.hf.integrableOn_compact isCompact_Icc

theorem abilityLaw_Icc_eq (M : AbilityModel) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Icc (0 : ℝ) 1) :
    abilityLaw M s = ENNReal.ofReal (∫ y in s, M.f y) := by
  rw [abilityLaw_apply M hs, inter_eq_left.mpr hsub]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (integrableOn_f M).mono_set hsub
  · filter_upwards [ae_restrict_mem hs] with y hy
    exact (M.hpos y (hsub hy)).le

theorem F_eq_integral (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    M.F a = ∫ y in Ioc 0 a, M.f y := by
  rw [M.hF a ha, intervalIntegral.integral_of_le ha.1]

theorem F_nonneg (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : 0 ≤ M.F a := by
  rw [F_eq_integral M ha]
  apply setIntegral_nonneg measurableSet_Ioc
  intro y hy
  exact (M.hpos y ⟨hy.1.le, hy.2.trans ha.2⟩).le

theorem abilityLaw_Iio (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    abilityLaw M (Iio a) = ENNReal.ofReal (M.F a) := by
  rw [abilityLaw_apply M measurableSet_Iio]
  have h1 : Iio a ∩ Icc (0 : ℝ) 1 = Ico 0 a := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ha.2 |>.trans' le_rfl⟩
  rw [h1, F_eq_integral M ha, ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (integrableOn_f M).mono_set (fun y hy => ⟨hy.1, hy.2.le.trans ha.2⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    exact (M.hpos y ⟨hy.1, hy.2.le.trans ha.2⟩).le

theorem abilityLaw_univ (M : AbilityModel) : abilityLaw M univ = 1 := by
  rw [abilityLaw_apply M MeasurableSet.univ, univ_inter]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_f M)]
  · rw [integral_Icc_eq_integral_Ioc, ← F_eq_integral M ⟨zero_le_one, le_rfl⟩, M.hF1,
      ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (M.hpos y hy).le

instance abilityLaw_isProb (M : AbilityModel) : IsProbabilityMeasure (abilityLaw M) :=
  ⟨abilityLaw_univ M⟩

theorem abilityLaw_Ici (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    abilityLaw M (Ici a) = ENNReal.ofReal (1 - M.F a) := by
  have hc : Ici a = (Iio a)ᶜ := by ext; simp
  rw [hc, prob_compl_eq_one_sub measurableSet_Iio, abilityLaw_Iio M ha,
    ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (F_nonneg M ha)]

theorem F_le_one (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : M.F a ≤ 1 := by
  have h := prob_le_one (μ := abilityLaw M) (s := Iio a)
  rw [abilityLaw_Iio M ha] at h
  exact (ENNReal.ofReal_le_one).mp h

instance profileLaw_isProb (M : AbilityModel) : IsProbabilityMeasure (profileLaw M) := by
  unfold profileLaw; infer_instance

/-- Binomial count of coordinates above a threshold `α ∈ [0,1]`. -/
theorem count_above (M : AbilityModel) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (profileLaw M).real
      {A | ((Finset.univ : Finset (Fin M.n)).filter (fun i => α ≤ A i)).card = k} =
      (M.n.choose k : ℝ) * (1 - M.F α) ^ k * (M.F α) ^ (M.n - k) := by
  classical
  set T : Finset (Fin M.n) → Set (Fin M.n → ℝ) :=
    fun S => Set.pi univ (fun i => if i ∈ S then Ici α else Iio α) with hT
  have hset : {A : Fin M.n → ℝ |
      ((Finset.univ : Finset (Fin M.n)).filter (fun i => α ≤ A i)).card = k} =
      ⋃ S ∈ (Finset.univ : Finset (Fin M.n)).powersetCard k, T S := by
    ext A
    simp only [mem_setOf_eq, mem_iUnion, Finset.mem_powersetCard, hT, Set.mem_pi,
      mem_univ, true_implies, exists_prop]
    constructor
    · intro h
      refine ⟨_, ⟨Finset.filter_subset _ _, h⟩, fun i => ?_⟩
      by_cases hi : α ≤ A i
      · simp [hi]
      · simp [hi, not_le.mp hi]
    · rintro ⟨S, ⟨_, hS⟩, hA⟩
      have : (Finset.univ : Finset (Fin M.n)).filter (fun i => α ≤ A i) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hA i
        by_cases hi : i ∈ S
        · simp only [hi, if_true, mem_Ici] at this; simp [hi, this]
        · simp only [hi, if_false, mem_Iio] at this; simp [hi, not_le.mpr this]
      rw [this, hS]
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin M.n)).powersetCard k)) T := by
    intro S _ S' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro A hA hA'
    apply hne
    ext i
    have h1 := hA i (mem_univ _)
    have h2 := hA' i (mem_univ _)
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all
    · exact absurd h1 (not_le.mpr h2)
    · exact absurd h2 (not_le.mpr h1)
  have hmeas : ∀ S ∈ (Finset.univ : Finset (Fin M.n)).powersetCard k, MeasurableSet (T S) := by
    intro S _
    apply MeasurableSet.univ_pi
    intro i
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Iio
  have hTS : ∀ S ∈ (Finset.univ : Finset (Fin M.n)).powersetCard k,
      profileLaw M (T S) = ENNReal.ofReal (1 - M.F α) ^ k * ENNReal.ofReal (M.F α) ^ (M.n - k) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    unfold profileLaw
    rw [hT, Measure.pi_pi]
    have : ∀ i : Fin M.n, abilityLaw M (if i ∈ S then Ici α else Iio α) =
        if i ∈ S then ENNReal.ofReal (1 - M.F α) else ENNReal.ofReal (M.F α) := by
      intro i
      split_ifs
      · exact abilityLaw_Ici M hα
      · exact abilityLaw_Iio M hα
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp [hS.2]
    · have : (Finset.univ.filter (fun i : Fin M.n => i ∉ S)) = Sᶜ := by ext; simp
      rw [this, Finset.card_compl, Fintype.card_fin, hS.2]
  have hm : profileLaw M {A : Fin M.n → ℝ |
      ((Finset.univ : Finset (Fin M.n)).filter (fun i => α ≤ A i)).card = k} =
      (M.n.choose k : ENNReal) *
        (ENNReal.ofReal (1 - M.F α) ^ k * ENNReal.ofReal (M.F α) ^ (M.n - k)) := by
    rw [hset, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hTS, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [measureReal_def, hm]
  have h0 : 0 ≤ M.F α := F_nonneg M hα
  have h1 : 0 ≤ 1 - M.F α := by linarith [F_le_one M hα]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1]
  simp [mul_assoc]

end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

/-- The entry set whose infimum is `amin`. -/
def entrySet (M : AbilityModel) (r : ℕ → ℝ) (cp : ℝ) : Set ℝ :=
  {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ cp ≤ expReward M r a}

theorem amin_le_of_mem (M : AbilityModel) (r : ℕ → ℝ) (cp a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : cp ≤ expReward M r a) : amin M r cp ≤ a := by
  classical
  have hmem : a ∈ {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ cp ≤ expReward M r a} := ⟨ha, hc⟩
  unfold amin
  split_ifs with hne
  · exact csInf_le ⟨0, fun y hy => hy.1.1⟩ hmem
  · exact absurd ⟨a, hmem⟩ hne

theorem le_amin_of_forall (M : AbilityModel) (r : ℕ → ℝ) (cp c : ℝ) (hc1 : c ≤ 1)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, cp ≤ expReward M r a → c ≤ a) : c ≤ amin M r cp := by
  classical
  unfold amin
  split_ifs with hne
  · exact le_csInf hne (fun a ha => h a ha.1 ha.2)
  · exact hc1

theorem amin_eq_one_of_lt (M : AbilityModel) (r : ℕ → ℝ) (cp : ℝ)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, expReward M r a < cp) : amin M r cp = 1 := by
  apply le_antisymm (amin_mem_Icc M r cp).2
  apply le_amin_of_forall M r cp 1 le_rfl
  intro a ha hc
  exact absurd hc (not_le.mpr (h a ha))

theorem ordCDF_nonneg (n j : ℕ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ ordCDF n j q := by
  unfold ordCDF
  apply Finset.sum_nonneg
  intro i _
  have : 0 ≤ 1 - q := by linarith [hq.2]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg this _)

theorem ordCDF_zero (n : ℕ) (q : ℝ) : ordCDF n 0 q = 1 := by
  unfold ordCDF
  have h := add_pow q (1 - q) n
  rw [show q + (1 - q) = 1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  rw [Finset.range_eq_Ico]
  have : Finset.Icc 0 n = Finset.Ico 0 (n + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem ordCDF_top (n : ℕ) (q : ℝ) : ordCDF n n q = q ^ n := by
  unfold ordCDF
  simp

theorem F_mem_Icc (M : AbilityModel) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    M.F a ∈ Icc (0 : ℝ) 1 := ⟨F_nonneg M ha, F_le_one M ha⟩

/-- Abel summation for the reward differentials. -/
theorem abel_sum (r : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (r j - r (j + 1)) =
      ∑ j ∈ Finset.Icc 1 n, r j - n * r (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

theorem expReward_equalSplit (M : AbilityModel) (budget : ℝ) (m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ M.n) (a : ℝ) :
    expReward M (equalSplit budget m) a =
      budget / m * ordCDF (M.n - 1) (M.n - m) (M.F a) := by
  unfold expReward
  rw [Finset.sum_eq_single m]
  · simp [equalSplit, hm1]
  · intro j hj hjm
    rw [Finset.mem_Icc] at hj
    have : equalSplit budget m j - equalSplit budget m (j + 1) = 0 := by
      unfold equalSplit
      rcases lt_or_gt_of_ne hjm with h | h
      · rw [if_pos ⟨hj.1, h.le⟩, if_pos ⟨by omega, by omega⟩]; ring
      · rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmn⟩) h

theorem equalSplit_feasible (n : ℕ) (budget : ℝ) (hb : 0 ≤ budget) (m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) : Feasible n budget (equalSplit budget m) := by
  have hbm : 0 ≤ budget / m := div_nonneg hb (Nat.cast_nonneg m)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [equalSplit]
  · intro j _ _
    unfold equalSplit
    split_ifs <;> first | exact le_rfl | exact hbm | omega
  · intro j hj
    unfold equalSplit
    rw [if_neg (by omega)]
  · unfold equalSplit
    split_ifs <;> first | exact hbm | exact le_rfl
  · unfold equalSplit
    rw [← Finset.sum_filter]
    have : (Finset.Icc 1 n).filter (fun j => 1 ≤ j ∧ j ≤ m) = Finset.Icc 1 m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [show m + 1 - 1 = m by omega, mul_div_cancel₀ _ hm0]

/-- The LP bound: at a fixed ability, a feasible allocation's expected reward is at most that of
some equal split. -/
theorem expReward_le_equalSplit (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ m ∈ Finset.Icc 1 M.n, expReward M r a ≤ expReward M (equalSplit budget m) a := by
  obtain ⟨hr0, hdec, hzero, hrn, hsum⟩ := hr
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  have hne : (Finset.Icc 1 M.n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  set H : ℕ → ℝ := fun j => ordCDF (M.n - 1) (M.n - j) (M.F a) with hH
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 M.n) (fun j => H j / j) hne
  refine ⟨m, hm, ?_⟩
  rw [Finset.mem_Icc] at hm
  rw [expReward_equalSplit M budget m hm.1 hm.2]
  have hq := F_mem_Icc M ha
  have hHm : 0 ≤ H m / m := div_nonneg (ordCDF_nonneg _ _ hq) (Nat.cast_nonneg m)
  have hδ : ∀ j ∈ Finset.Icc 1 M.n, 0 ≤ r j - r (j + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases lt_or_eq_of_le hj.2 with h | h
    · linarith [hdec j hj.1 hj.2]
    · rw [h, hzero (M.n + 1) (by omega)]; linarith
  have step1 : expReward M r a ≤
      ∑ j ∈ Finset.Icc 1 M.n, (r j - r (j + 1)) * ((j : ℝ) * (H m / m)) := by
    unfold expReward
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hδ j hj)
    have h1 := hmax j hj
    have hj0 : (0 : ℝ) < j := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast this
    have : H j = j * (H j / j) := by field_simp
    calc ordCDF (M.n - 1) (M.n - j) (M.F a) = H j := rfl
      _ = j * (H j / j) := this
      _ ≤ j * (H m / m) := mul_le_mul_of_nonneg_left h1 hj0.le
  have step2 : ∑ j ∈ Finset.Icc 1 M.n, (r j - r (j + 1)) * ((j : ℝ) * (H m / m)) =
      (∑ j ∈ Finset.Icc 1 M.n, r j) * (H m / m) := by
    have abel_sum_zero : ∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * (r j - r (j + 1)) =
        ∑ j ∈ Finset.Icc 1 M.n, r j := by
      rw [abel_sum, hzero (M.n + 1) (by omega)]; ring
    rw [← abel_sum_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  calc expReward M r a ≤ _ := step1
    _ = (∑ j ∈ Finset.Icc 1 M.n, r j) * (H m / m) := step2
    _ ≤ budget * (H m / m) := mul_le_mul_of_nonneg_right hsum hHm
    _ = budget / m * ordCDF (M.n - 1) (M.n - m) (M.F a) := by rw [hH]; ring

theorem continuousOn_F (M : AbilityModel) : ContinuousOn M.F (Icc (0 : ℝ) 1) := by
  have h : ContinuousOn (fun a => ∫ y in (0 : ℝ)..a, M.f y) (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := M.f)
      (a := 0) (b := 1) (by rw [uIcc_of_le zero_le_one]; exact integrableOn_f M)
    rwa [uIcc_of_le zero_le_one] at this
  exact h.congr (fun a ha => M.hF a ha)

/-- Winner-take-all with `budget > cp` attracts entry below the top ability. -/
theorem amin_wta_lt_one (M : AbilityModel) (budget cp : ℝ) (hbudget : cp < budget) :
    amin M (equalSplit budget 1) cp < 1 := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  set g : ℝ → ℝ := fun a => budget * M.F a ^ (M.n - 1) with hg
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_F M).pow _)
  have hg1 : g 1 = budget := by simp [hg, M.hF1]
  have hcw := hgc 1 ⟨zero_le_one, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨ε, hε, hball⟩ := hcw (budget - cp) (by linarith)
  set x : ℝ := max 0 (1 - ε / 2) with hx
  have hx0 : 0 ≤ x := le_max_left _ _
  have hx1 : x < 1 := max_lt (by norm_num) (by linarith)
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
  have hdist : dist x 1 < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : 1 - ε / 2 ≤ x := le_max_right _ _
      linarith
    · linarith
  have hgx := hball hxI hdist
  rw [Real.dist_eq, hg1, abs_lt] at hgx
  have hle : amin M (equalSplit budget 1) cp ≤ x := by
    apply amin_le_of_mem M _ cp x hxI
    rw [expReward_equalSplit M budget 1 le_rfl hn1, ordCDF_top]
    simp only [Nat.cast_one, div_one]
    have : g x = budget * M.F x ^ (M.n - 1) := rfl
    linarith
  linarith

/-- An even split across all `n` ranks attracts nobody when `budget < n cp`. -/
theorem amin_all_eq_one (M : AbilityModel) (budget cp : ℝ)
    (hupper : budget < (M.n : ℝ) * cp) : amin M (equalSplit budget M.n) cp = 1 := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  apply amin_eq_one_of_lt
  intro a _
  rw [expReward_equalSplit M budget M.n hn1 le_rfl, Nat.sub_self, ordCDF_zero, mul_one]
  have hn0 : (0 : ℝ) < M.n := by exact_mod_cast (show 0 < M.n by omega)
  rw [div_lt_iff₀ hn0]; linarith

theorem sup_filter_mem (s : Finset ℕ) (p : ℕ → Prop) {inst : DecidablePred p}
    (h : ∃ m ∈ s, p m) : (s.filter p).sup id ∈ s ∧ p ((s.filter p).sup id) := by
  have hne : (s.filter p).Nonempty := by
    obtain ⟨m, hm, hp⟩ := h; exact ⟨m, Finset.mem_filter.mpr ⟨hm, hp⟩⟩
  obtain ⟨ms, hms, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hsup]
  exact Finset.mem_filter.mp hms

theorem mstarP_spec (M : AbilityModel) (budget cp : ℝ) :
    mstarP M budget cp ∈ Finset.Icc 1 M.n ∧
      ∀ k ∈ Finset.Icc 1 M.n, amin M (equalSplit budget (mstarP M budget cp)) cp ≤
        amin M (equalSplit budget k) cp := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  have hne : (Finset.Icc 1 M.n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 M.n)
    (fun m => amin M (equalSplit budget m) cp) hne
  unfold mstarP
  exact sup_filter_mem _ _ ⟨m0, hm0, hmin⟩

end InnovContest.Rewards



open MeasureTheory Set

namespace InnovContest.Rewards

theorem failProb_eq (M : AbilityModel) (r : ℕ → ℝ) (cp : ℝ) :
    failProb M r cp = M.F (amin M r cp) ^ M.n := by
  have h := count_above M (amin M r cp) (amin_mem_Icc M r cp) 0
  have hs : {A : Fin M.n → ℝ | ∀ i, A i < amin M r cp} =
      {A | ((Finset.univ : Finset (Fin M.n)).filter (fun i => amin M r cp ≤ A i)).card = 0} := by
    ext A
    simp only [Set.mem_setOf_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_le]
  unfold failProb
  rw [hs, h]
  simp

theorem intervalIntegrable_f (M : AbilityModel) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable M.f volume a b := by
  apply IntegrableOn.intervalIntegrable
  apply (integrableOn_f M).mono_set
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with hx | hx
  · exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · exact ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩

theorem F_sub_eq (M : AbilityModel) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : M.F b - M.F a = ∫ y in a..b, M.f y := by
  rw [M.hF a ha, M.hF b hb]
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_f M ⟨le_rfl, zero_le_one⟩ hb)
    (intervalIntegrable_f M ⟨le_rfl, zero_le_one⟩ ha)

theorem F_mono (M : AbilityModel) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : M.F a ≤ M.F b := by
  have h := F_sub_eq M ha hb
  have : 0 ≤ ∫ y in a..b, M.f y := by
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    exact (M.hpos y ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩).le
  linarith

theorem F_strictMono (M : AbilityModel) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b) : M.F a < M.F b := by
  have h := F_sub_eq M ha hb
  have : 0 < ∫ y in a..b, M.f y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_f M ha hb) _ hab
    intro y hy
    exact M.hpos y ⟨ha.1.trans hy.1.le, hy.2.le.trans hb.2⟩
  linarith

theorem failProb_mono (M : AbilityModel) (r s : ℕ → ℝ) (cp : ℝ)
    (h : amin M r cp ≤ amin M s cp) : failProb M r cp ≤ failProb M s cp := by
  rw [failProb_eq, failProb_eq]
  exact pow_le_pow_left₀ (F_nonneg M (amin_mem_Icc M r cp))
    (F_mono M (amin_mem_Icc M r cp) (amin_mem_Icc M s cp) h) _

theorem failProb_strictMono (M : AbilityModel) (r s : ℕ → ℝ) (cp : ℝ)
    (h : amin M r cp < amin M s cp) : failProb M r cp < failProb M s cp := by
  rw [failProb_eq, failProb_eq]
  have hn : M.n ≠ 0 := by have := M.hn; omega
  exact pow_lt_pow_left₀ (F_strictMono M (amin_mem_Icc M r cp) (amin_mem_Icc M s cp) h)
    (F_nonneg M (amin_mem_Icc M r cp)) hn

theorem feasible_antitone (n : ℕ) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible n budget r)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n + 1) : r j ≤ r i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (hr.2.1 k (le_trans hi hik) (by omega)).trans (ih (by omega))

theorem feasible_nonneg (n : ℕ) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible n budget r)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 ≤ r j :=
  hr.2.2.2.1.trans (feasible_antitone n budget r hr hj1 hjn (by omega))

theorem expReward_nonneg (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : 0 ≤ expReward M r a := by
  unfold expReward
  apply Finset.sum_nonneg
  intro j hj
  rw [Finset.mem_Icc] at hj
  apply mul_nonneg _ (ordCDF_nonneg _ _ (F_mem_Icc M ha))
  have := feasible_antitone M.n budget r hr hj.1 (Nat.le_succ j) (by omega)
  linarith

theorem numRewards_wta (n : ℕ) (hn : 1 ≤ n) (budget : ℝ) (hb : 0 < budget) :
    numRewards n (equalSplit budget 1) = 1 := by
  unfold numRewards
  have : (Finset.Icc 1 n).filter (fun j => 0 < equalSplit budget 1 j) = {1} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    unfold equalSplit
    constructor
    · rintro ⟨_, h3⟩
      split_ifs at h3 with h
      · omega
      · exact absurd h3 (lt_irrefl 0)
    · rintro rfl
      refine ⟨⟨le_rfl, hn⟩, ?_⟩
      simpa using hb
  rw [this, Finset.card_singleton]

theorem single_reward_zero (n : ℕ) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible n budget r)
    (h1 : numRewards n r ≤ 1) {j : ℕ} (hj : 2 ≤ j) : r j = 0 := by
  by_cases hjn : n < j
  · exact hr.2.2.1 j hjn
  push_neg at hjn
  have h2n : 2 ≤ n := hj.trans hjn
  have hr2 : r 2 ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hr1 : 0 < r 1 := lt_of_lt_of_le hpos (feasible_antitone n budget r hr le_rfl
      (by norm_num) (by omega))
    have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun j => 0 < r j) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hr1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, h2n⟩, hpos⟩
    have := Finset.card_le_card hsub
    unfold numRewards at h1
    simp at this
    omega
  have := feasible_antitone n budget r hr (by norm_num : 1 ≤ 2) hj (by omega)
  have := feasible_nonneg n budget r hr (by omega : 1 ≤ j) hjn
  linarith

theorem amin_wta_le_single (M : AbilityModel) (budget cp : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) (h1 : numRewards M.n r ≤ 1) :
    amin M (equalSplit budget 1) cp ≤ amin M r cp := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  apply le_amin_of_forall M r cp _ (amin_mem_Icc M _ cp).2
  intro a ha hc
  apply amin_le_of_mem M _ cp a ha
  have hz := fun j (hj : 2 ≤ j) => single_reward_zero M.n budget r hr h1 hj
  have hexp : expReward M r a = r 1 * ordCDF (M.n - 1) (M.n - 1) (M.F a) := by
    unfold expReward
    rw [Finset.sum_eq_single 1]
    · rw [hz 2 le_rfl, sub_zero]
    · intro j hj hj1
      rw [Finset.mem_Icc] at hj
      rw [hz j (by omega), hz (j + 1) (by omega), sub_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩) h
  have hr1 : r 1 ≤ budget := by
    have hs := hr.2.2.2.2
    have : r 1 ≤ ∑ j ∈ Finset.Icc 1 M.n, r j :=
      Finset.single_le_sum (fun j hj => feasible_nonneg M.n budget r hr
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
    linarith
  rw [expReward_equalSplit M budget 1 le_rfl hn1]
  rw [hexp] at hc
  have hH := ordCDF_nonneg (M.n - 1) (M.n - 1) (F_mem_Icc M ha)
  simp only [Nat.cast_one, div_one]
  nlinarith

theorem objective_lt_wta (M : AbilityModel) (budget cp cf : ℝ) (hcf : 0 ≤ cf) (r : ℕ → ℝ)
    (hG : bestExpected M r cp < bestExpected M (equalSplit budget 1) cp)
    (hD : failProb M (equalSplit budget 1) cp ≤ failProb M r cp) :
    firmObjective M r cp cf < firmObjective M (equalSplit budget 1) cp cf := by
  unfold firmObjective
  nlinarith [mul_le_mul_of_nonneg_left hD hcf]

theorem amin_zero (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) : amin M r 0 = 0 := by
  apply le_antisymm _ (amin_mem_Icc M r 0).1
  exact amin_le_of_mem M r 0 0 ⟨le_rfl, zero_le_one⟩
    (expReward_nonneg M budget r hr ⟨le_rfl, zero_le_one⟩)

theorem failProb_zero (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) : failProb M r 0 = 0 := by
  rw [failProb_eq, amin_zero M budget r hr]
  have hF0 : M.F 0 = 0 := by
    rw [M.hF 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]
  rw [hF0]
  exact zero_pow (by have := M.hn; omega)


end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

theorem continuous_ordCDF (N k : ℕ) : Continuous (fun q : ℝ => ordCDF N k q) := by
  unfold ordCDF
  exact continuous_finset_sum _ (fun i _ => by fun_prop)

theorem ordCDF_le_one (N k : ℕ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : ordCDF N k q ≤ 1 := by
  rw [← ordCDF_zero N q]
  unfold ordCDF
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i _ _
    have : 0 ≤ 1 - q := by linarith [hq.2]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg this _)

/-- Cross-multiplied monotonicity of `ordCDF N k q / q ^ N`. -/
theorem ordCDF_cross (N k : ℕ) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') (hq' : q' ≤ 1) :
    ordCDF N k q' * q ^ N ≤ ordCDF N k q * q' ^ N := by
  unfold ordCDF
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_Icc] at hi
  have e1 : q ^ N = q ^ i * q ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.2]
  have e2 : q' ^ N = q' ^ i * q' ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.2]
  rw [e1, e2]
  have h0 : 0 ≤ q * (1 - q') := mul_nonneg hq (by linarith)
  have key : (q * (1 - q')) ^ (N - i) ≤ (q' * (1 - q)) ^ (N - i) :=
    pow_le_pow_left₀ h0 (by nlinarith) _
  have hc : 0 ≤ (N.choose i : ℝ) * (q' ^ i * q ^ i) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (hq.trans hqq) _) (pow_nonneg hq _))
  calc (N.choose i : ℝ) * q' ^ i * (1 - q') ^ (N - i) * (q ^ i * q ^ (N - i))
      = (N.choose i : ℝ) * (q' ^ i * q ^ i) * (q * (1 - q')) ^ (N - i) := by
        rw [mul_pow]; ring
    _ ≤ (N.choose i : ℝ) * (q' ^ i * q ^ i) * (q' * (1 - q)) ^ (N - i) :=
        mul_le_mul_of_nonneg_left key hc
    _ = (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) * (q' ^ i * q' ^ (N - i)) := by
        rw [mul_pow]; ring

theorem continuousOn_expReward_eq (M : AbilityModel) (budget : ℝ) (m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ M.n) :
    ContinuousOn (expReward M (equalSplit budget m)) (Icc (0 : ℝ) 1) := by
  have h : ContinuousOn (fun a => budget / m * ordCDF (M.n - 1) (M.n - m) (M.F a))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuous_ordCDF _ _).comp_continuousOn (continuousOn_F M))
  exact h.congr (fun a _ => expReward_equalSplit M budget m hm1 hmn a)

/-- The entry threshold is attained when the expected reward is continuous. -/
theorem amin_attained (M : AbilityModel) (r : ℕ → ℝ) (cp : ℝ)
    (hc : ContinuousOn (expReward M r) (Icc (0 : ℝ) 1))
    (hne : ∃ a ∈ Icc (0 : ℝ) 1, cp ≤ expReward M r a) :
    cp ≤ expReward M r (amin M r cp) := by
  classical
  have hS : {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ cp ≤ expReward M r a}.Nonempty := by
    obtain ⟨a, ha, h⟩ := hne; exact ⟨a, ha, h⟩
  have hcl : IsClosed {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ cp ≤ expReward M r a} := by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := cp))
    exact this
  have hmem := hcl.csInf_mem hS ⟨0, fun y hy => hy.1.1⟩
  have : amin M r cp = sInf {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ cp ≤ expReward M r a} := by
    unfold amin; rw [if_pos hS]
  rw [this]
  exact hmem.2

/-- A continuous function exceeding `cp` at `b ∈ (0,1]` exceeds it slightly to the left. -/
theorem exists_left_of_gt {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {b cp : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hgb : cp < g b) :
    ∃ x ∈ Icc (0 : ℝ) 1, x < b ∧ cp < g x := by
  have hcw := hg b ⟨hb0.le, hb1⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨ε, hε, hball⟩ := hcw (g b - cp) (by linarith)
  set x : ℝ := max 0 (b - ε / 2) with hx
  have hx0 : 0 ≤ x := le_max_left _ _
  have hxb : x < b := max_lt hb0 (by linarith)
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hxb.le.trans hb1⟩
  have hdist : dist x b < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : b - ε / 2 ≤ x := le_max_right _ _
      linarith
    · linarith
  have hgx := hball hxI hdist
  rw [Real.dist_eq, abs_lt] at hgx
  exact ⟨x, hxI, hxb, by linarith⟩

/-- Winner-take-all is weakly participation-maximal among equal splits. -/
def WtaBest (M : AbilityModel) (budget cp : ℝ) : Prop :=
  ∀ m ∈ Finset.Icc 1 M.n,
    amin M (equalSplit budget 1) cp ≤ amin M (equalSplit budget m) cp

theorem wtaBest_small (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp)
    (hb : budget < 2 * cp) : WtaBest M budget cp := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  rcases eq_or_lt_of_le hm.1 with h | h
  · rw [← h]
  · have hlt1 : ∀ a ∈ Icc (0 : ℝ) 1, expReward M (equalSplit budget m) a < cp := by
      intro a ha
      rw [expReward_equalSplit M budget m hm.1 hm.2]
      have h1 := ordCDF_le_one (M.n - 1) (M.n - m) (F_mem_Icc M ha)
      have h0 := ordCDF_nonneg (M.n - 1) (M.n - m) (F_mem_Icc M ha)
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
      by_cases hbn : budget ≤ 0
      · have : budget / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hbn (by linarith)
        nlinarith
      push_neg at hbn
      have : budget / m ≤ budget / 2 := div_le_div_of_nonneg_left hbn.le (by norm_num) hm2
      nlinarith
    rw [amin_eq_one_of_lt M (equalSplit budget m) cp hlt1]
    exact (amin_mem_Icc M _ cp).2

theorem amin_wta_pos (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp) (hb : cp < budget) :
    0 < amin M (equalSplit budget 1) cp := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  have hatt := amin_attained M _ cp (continuousOn_expReward_eq M budget 1 le_rfl hn1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      rw [expReward_equalSplit M budget 1 le_rfl hn1, ordCDF_top, M.hF1]; simp; linarith⟩
  rcases eq_or_lt_of_le (amin_mem_Icc M (equalSplit budget 1) cp).1 with h | h
  · exfalso
    rw [← h, expReward_equalSplit M budget 1 le_rfl hn1, ordCDF_top] at hatt
    have hF0 : M.F 0 = 0 := by
      rw [M.hF 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]
    rw [hF0, zero_pow (by have := M.hn; omega)] at hatt
    linarith
  · exact h

/-- Downward closure in the budget. -/
theorem wtaBest_mono (M : AbilityModel) (cp B B' : ℝ) (hcp : 0 < cp) (hB' : cp < B')
    (hBB : B' < B) (hP : WtaBest M B cp) : WtaBest M B' cp := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  intro m hm
  have hm' := Finset.mem_Icc.mp hm
  by_contra hlt
  push_neg at hlt
  set a := amin M (equalSplit B' m) cp with ha
  have haI : a ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M _ cp
  -- `a` lies in the entry set of the `m`-split at budget `B'`
  have hSne : ∃ x ∈ Icc (0 : ℝ) 1, cp ≤ expReward M (equalSplit B' m) x := by
    by_contra hno
    push_neg at hno
    have h0 := amin_eq_one_of_lt M _ cp hno
    have h1 := (amin_mem_Icc M (equalSplit B' 1) cp).2
    have : a = 1 := ha.trans h0
    linarith
  have haS := amin_attained M _ cp (continuousOn_expReward_eq M B' m hm'.1 hm'.2) hSne
  rw [← ha, expReward_equalSplit M B' m hm'.1 hm'.2] at haS
  -- but not in that of winner-take-all at `B'`
  have ha1 : B' * M.F a ^ (M.n - 1) < cp := by
    by_contra hge
    push_neg at hge
    have := amin_le_of_mem M (equalSplit B' 1) cp a haI (by
      rw [expReward_equalSplit M B' 1 le_rfl hn1, ordCDF_top]; simpa using hge)
    linarith
  set b := amin M (equalSplit B 1) cp with hb
  have hbI : b ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M _ cp
  have hb0 : 0 < b := amin_wta_pos M B cp hcp (hB'.trans hBB)
  have hbS : cp ≤ B * M.F b ^ (M.n - 1) := by
    have := amin_attained M _ cp (continuousOn_expReward_eq M B 1 le_rfl hn1)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by
        rw [expReward_equalSplit M B 1 le_rfl hn1, ordCDF_top, M.hF1]; simp; linarith⟩
    rw [← hb, expReward_equalSplit M B 1 le_rfl hn1, ordCDF_top] at this
    simpa using this
  set h := fun q => ordCDF (M.n - 1) (M.n - m) q with hh
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hB'0 : 0 < B' := by linarith
  have hB0 : 0 < B := by linarith
  -- `m F(a)^{n-1} < h(F a)`
  have hi : (m : ℝ) * M.F a ^ (M.n - 1) < h (M.F a) := by
    have : B' * M.F a ^ (M.n - 1) < B' / m * h (M.F a) := lt_of_lt_of_le ha1 haS
    rw [div_mul_eq_mul_div, lt_div_iff₀ hm0] at this
    nlinarith
  have hFb : 0 < M.F b := by
    have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hbI hb0
    have hF0 : M.F 0 = 0 := by
      rw [M.hF 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]
    linarith
  by_cases hba : a < b
  · -- `a` already beats winner-take-all at budget `B`
    have : amin M (equalSplit B m) cp ≤ a := by
      apply amin_le_of_mem M _ cp a haI
      rw [expReward_equalSplit M B m hm'.1 hm'.2]
      have h0 := ordCDF_nonneg (M.n - 1) (M.n - m) (F_mem_Icc M haI)
      have : B' / m ≤ B / m := div_le_div_of_nonneg_right hBB.le hm0.le
      nlinarith
    have := hP m hm
    linarith
  push_neg at hba
  have hFab : M.F b ≤ M.F a := F_mono M hbI haI hba
  have hFa : 0 < M.F a := lt_of_lt_of_le hFb hFab
  have hcross := ordCDF_cross (M.n - 1) (M.n - m) (F_nonneg M hbI) hFab (F_le_one M haI)
  have hpa : 0 < M.F a ^ (M.n - 1) := pow_pos hFa _
  have hpb : 0 < M.F b ^ (M.n - 1) := pow_pos hFb _
  -- hence `m F(b)^{n-1} < h(F b)`
  have hj : (m : ℝ) * M.F b ^ (M.n - 1) < h (M.F b) := by
    have h1 : (m : ℝ) * M.F a ^ (M.n - 1) * M.F b ^ (M.n - 1) <
        h (M.F a) * M.F b ^ (M.n - 1) := mul_lt_mul_of_pos_right hi hpb
    have h2 : M.F a ^ (M.n - 1) * ((m : ℝ) * M.F b ^ (M.n - 1)) <
        M.F a ^ (M.n - 1) * h (M.F b) := by
      calc M.F a ^ (M.n - 1) * ((m : ℝ) * M.F b ^ (M.n - 1))
          = (m : ℝ) * M.F a ^ (M.n - 1) * M.F b ^ (M.n - 1) := by ring
        _ < h (M.F a) * M.F b ^ (M.n - 1) := h1
        _ ≤ h (M.F b) * M.F a ^ (M.n - 1) := hcross
        _ = M.F a ^ (M.n - 1) * h (M.F b) := by ring
    exact lt_of_mul_lt_mul_left h2 hpa.le
  have hgb : cp < expReward M (equalSplit B m) b := by
    rw [expReward_equalSplit M B m hm'.1 hm'.2]
    have : B * M.F b ^ (M.n - 1) < B / m * h (M.F b) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hm0]
      nlinarith
    linarith
  obtain ⟨x, hxI, hxb, hx⟩ := exists_left_of_gt
    (continuousOn_expReward_eq M B m hm'.1 hm'.2) hb0 hbI.2 hgb
  have h1 := amin_le_of_mem M _ cp x hxI hx.le
  have h2 := hP m hm
  linarith

end InnovContest.Rewards



open MeasureTheory Set

namespace InnovContest.Rewards

/-- The marginal-performance density `y ↦ y · R'(y)` on `[0,1]` (ranks `1,…,n-1`). -/
noncomputable def rho (M : AbilityModel) (r : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (M.n - 1), (r j - r (j + 1)) * (y * ordPDF (M.n - 1) (M.n - j) M.F M.f y)

theorem continuousOn_ordPDF (M : AbilityModel) (N k : ℕ) :
    ContinuousOn (fun y => ordPDF N k M.F M.f y) (Icc (0 : ℝ) 1) := by
  unfold ordPDF
  have hF := continuousOn_F M
  exact ((((continuousOn_const.mul continuousOn_const).mul (hF.pow _)).mul
    ((continuousOn_const.sub hF).pow _)).mul M.hf)

theorem continuousOn_rho (M : AbilityModel) (r : ℕ → ℝ) :
    ContinuousOn (rho M r) (Icc (0 : ℝ) 1) := by
  unfold rho
  apply continuousOn_finset_sum
  intro j _
  exact continuousOn_const.mul (continuousOn_id.mul (continuousOn_ordPDF M _ _))

theorem ordPDF_nonneg (M : AbilityModel) (N k : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ ordPDF N k M.F M.f y := by
  unfold ordPDF
  have h0 := F_nonneg M hy
  have h1 : 0 ≤ 1 - M.F y := by linarith [F_le_one M hy]
  have h2 := (M.hpos y hy).le
  positivity

theorem rho_nonneg (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ rho M r y := by
  unfold rho
  apply Finset.sum_nonneg
  intro j hj
  rw [Finset.mem_Icc] at hj
  have := hr.2.1 j hj.1 (by omega)
  exact mul_nonneg (by linarith) (mul_nonneg hy.1 (ordPDF_nonneg M _ _ hy))

theorem intervalIntegrable_of_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hg.mono
  intro x hx
  rw [mem_uIcc] at hx
  rcases hx with hx | hx
  · exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · exact ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩

theorem xstar_eq_integral (M : AbilityModel) (r : ℕ → ℝ) (cp a : ℝ)
    (ha : amin M r cp ≤ a) (ha1 : a ≤ 1) :
    xstar M r cp a = ∫ y in (amin M r cp)..a, rho M r y := by
  have hα := amin_mem_Icc M r cp
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨hα.1.trans ha, ha1⟩
  unfold xstar
  rw [if_neg (not_lt.mpr ha)]
  unfold rho
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul]
  · intro j _
    apply IntervalIntegrable.const_mul
    exact intervalIntegrable_of_Icc (continuousOn_id.mul (continuousOn_ordPDF M _ _)) hα haI

/-- The equilibrium payoff as a function of the top ability. -/
noncomputable def psi (M : AbilityModel) (r : ℕ → ℝ) (cp a : ℝ) : ℝ :=
  if amin M r cp ≤ a then xstar M r cp a else 0

theorem psi_eq_setIntegral (M : AbilityModel) (r : ℕ → ℝ) (cp a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    psi M r cp a = ∫ y in Ioc (amin M r cp) 1, (Iic a).indicator (rho M r) y := by
  rw [setIntegral_indicator measurableSet_Iic]
  unfold psi
  split_ifs with h
  · rw [xstar_eq_integral M r cp a h ha.2, intervalIntegral.integral_of_le h]
    have hset : Ioc (amin M r cp) 1 ∩ Iic a = Ioc (amin M r cp) a := by
      ext y; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans ha.2⟩, h2⟩
    rw [hset]
  · push_neg at h
    have : Ioc (amin M r cp) 1 ∩ Iic a = ∅ := by
      ext y; simp only [mem_Ioc, mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩; linarith
    rw [this, Measure.restrict_empty, integral_zero_measure]

theorem integral_rho_nonneg (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) : 0 ≤ ∫ y in a..b, rho M r y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  exact rho_nonneg M budget r hr ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩

theorem psi_nonneg (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    (cp : ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : 0 ≤ psi M r cp a := by
  unfold psi
  split_ifs with h
  · rw [xstar_eq_integral M r cp a h ha.2]
    exact integral_rho_nonneg M budget r hr (amin_mem_Icc M r cp) ha h
  · exact le_rfl

theorem psi_mono (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    (cp : ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    psi M r cp a ≤ psi M r cp b := by
  have hα := amin_mem_Icc M r cp
  by_cases h : amin M r cp ≤ a
  · have hb' : amin M r cp ≤ b := h.trans hab
    unfold psi
    rw [if_pos h, if_pos hb', xstar_eq_integral M r cp a h ha.2,
      xstar_eq_integral M r cp b hb' hb.2,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Icc (continuousOn_rho M r) hα ha)
        (intervalIntegrable_of_Icc (continuousOn_rho M r) ha hb)]
    linarith [integral_rho_nonneg M budget r hr ha hb hab]
  · have : psi M r cp a = 0 := by unfold psi; rw [if_neg h]
    rw [this]
    exact psi_nonneg M budget r hr cp hb

end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

theorem univ_nonempty_fin (M : AbilityModel) : (Finset.univ : Finset (Fin M.n)).Nonempty :=
  ⟨⟨0, by have := M.hn; omega⟩, Finset.mem_univ _⟩

/-- The highest ability in a profile. -/
noncomputable def amax (M : AbilityModel) (A : Fin M.n → ℝ) : ℝ :=
  Finset.univ.sup' (univ_nonempty_fin M) A

theorem measurable_amax (M : AbilityModel) : Measurable (amax M) := by
  have := Finset.measurable_sup' (univ_nonempty_fin M)
    (f := fun i (A : Fin M.n → ℝ) => A i) (fun i _ => measurable_pi_apply i)
  convert this using 1
  ext A
  simp [amax, Finset.sup'_apply]

theorem bestSubmission_eq_psi (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) (cp : ℝ) (A : Fin M.n → ℝ) (hA : ∀ i, A i ∈ Icc (0 : ℝ) 1) :
    bestSubmission M r cp A = psi M r cp (amax M A) := by
  have hdef : bestSubmission M r cp A =
      Finset.univ.sup' (univ_nonempty_fin M) (fun i => psi M r cp (A i)) := rfl
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (univ_nonempty_fin M) A
  have hmax : amax M A = A i0 := hi0
  rw [hdef]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    apply psi_mono M budget r hr cp (hA i) (by rw [hmax]; exact hA i0)
    exact Finset.le_sup' A (Finset.mem_univ i)
  · rw [hmax]
    exact Finset.le_sup' (fun i => psi M r cp (A i)) (Finset.mem_univ i0)

theorem ae_profile_mem (M : AbilityModel) :
    ∀ᵐ A ∂(profileLaw M), ∀ i, A i ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ y ∂(abilityLaw M), y ∈ Icc (0 : ℝ) 1 := by
    unfold abilityLaw
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  exact (Measure.tendsto_eval_ae_ae (i := i)).eventually h1

theorem profile_amax_lt (M : AbilityModel) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (profileLaw M).real {A | amax M A < y} = M.F y ^ M.n := by
  have hs : {A : Fin M.n → ℝ | amax M A < y} = Set.pi univ (fun _ => Iio y) := by
    ext A
    simp only [mem_setOf_eq, amax, Finset.sup'_lt_iff, Finset.mem_univ, true_implies,
      Set.mem_pi, mem_univ, mem_Iio]
  rw [hs, measureReal_def]
  unfold profileLaw
  rw [Measure.pi_pi]
  simp only [abilityLaw_Iio M hy, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (F_nonneg M hy)]

theorem profile_le_amax (M : AbilityModel) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (profileLaw M).real {A | y ≤ amax M A} = 1 - M.F y ^ M.n := by
  have hs : {A : Fin M.n → ℝ | y ≤ amax M A} = {A | amax M A < y}ᶜ := by
    ext A; simp
  rw [hs, measureReal_compl (measurableSet_lt (measurable_amax M) measurable_const),
    profile_amax_lt M hy, probReal_univ]

/-- One-dimensional formula for the expected best submission. -/
theorem bestExpected_eq (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) (cp : ℝ) :
    bestExpected M r cp =
      ∫ y in Ioc (amin M r cp) 1, rho M r y * (1 - M.F y ^ M.n) := by
  have hα := amin_mem_Icc M r cp
  set α := amin M r cp with hαdef
  set ν : Measure ℝ := volume.restrict (Ioc α 1) with hν
  set ρt : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (rho M r) with hρt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_rho M r)
  have hbound : ∀ y, ‖ρt y‖ ≤ max C 0 := by
    intro y
    rw [hρt]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have hρtm : AEStronglyMeasurable ρt ν := by
    have : AEStronglyMeasurable ρt volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        ((continuousOn_rho M r).aestronglyMeasurable measurableSet_Icc)
    exact this.mono_measure Measure.restrict_le_self
  have hsub : Ioc α 1 ⊆ Icc (0 : ℝ) 1 := fun y hy => ⟨hα.1.trans hy.1.le, hy.2⟩
  -- the kernel
  set K : (Fin M.n → ℝ) → ℝ → ℝ := fun A y => (Iic (amax M A)).indicator ρt y with hK
  have hpsi : ∀ A : Fin M.n → ℝ, (∀ i, A i ∈ Icc (0 : ℝ) 1) →
      bestSubmission M r cp A = ∫ y, K A y ∂ν := by
    intro A hA
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (univ_nonempty_fin M) A
    have hmI : amax M A ∈ Icc (0 : ℝ) 1 := by
      have : amax M A = A i0 := hi0
      rw [this]; exact hA i0
    rw [bestSubmission_eq_psi M budget r hr cp A hA, psi_eq_setIntegral M r cp _ hmI]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [hK, hρt]
    by_cases hya : y ∈ Iic (amax M A)
    · rw [indicator_of_mem hya, indicator_of_mem hya, indicator_of_mem (hsub hy)]
    · rw [indicator_of_notMem hya, indicator_of_notMem hya]
  have hS : MeasurableSet {p : (Fin M.n → ℝ) × ℝ | p.2 ≤ amax M p.1} :=
    measurableSet_le measurable_snd ((measurable_amax M).comp measurable_fst)
  have hKp : Function.uncurry K =
      {p : (Fin M.n → ℝ) × ℝ | p.2 ≤ amax M p.1}.indicator (fun p => ρt p.2) := by
    ext ⟨A, y⟩
    simp only [Function.uncurry_apply_pair, hK, indicator, mem_Iic, mem_setOf_eq]
  have hint : Integrable (Function.uncurry K) ((profileLaw M).prod ν) := by
    have hfin : IsFiniteMeasure ν := by
      rw [hν]; exact isFiniteMeasure_restrict.mpr (by simp)
    rw [hKp]
    apply Integrable.of_bound _ (max C 0)
    · exact Filter.Eventually.of_forall (fun p => (norm_indicator_le_norm_self _ _).trans
        (hbound p.2))
    · exact (hρtm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator hS
  unfold bestExpected
  rw [integral_congr_ae ((ae_profile_mem M).mono (fun A hA => hpsi A hA))]
  rw [integral_integral_swap hint]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have hyI := hsub hy
  have hKy : (fun A => K A y) =
      {A : Fin M.n → ℝ | y ≤ amax M A}.indicator (fun _ => ρt y) := by
    ext A; simp only [hK, indicator, mem_Iic, mem_setOf_eq]
  simp only
  rw [hKy, integral_indicator_const _ (measurableSet_le measurable_const (measurable_amax M)),
    profile_le_amax M hyI, smul_eq_mul, hρt, indicator_of_mem hyI]
  ring

end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

theorem ordCDF_succ (N k : ℕ) (hk : k ≤ N) (q : ℝ) :
    ordCDF N k q = ordCDF N (k + 1) q + (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) := by
  unfold ordCDF
  have : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp)]
  ring

theorem choose_id1 (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (N.choose k : ℝ) * k = N * ((N - 1).choose (k - 1) : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq M k'
  simp only [Nat.add_sub_cancel]
  have h' : ((M + 1 : ℕ) : ℝ) * (M.choose k' : ℝ) =
      ((M + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

theorem choose_id2 (N k : ℕ) (hk1 : 1 ≤ N) (hkN : k ≤ N) :
    (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) = N * ((N - 1).choose k : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := Nat.choose_mul_succ_eq M k
  simp only [Nat.add_sub_cancel]
  have h' : (M.choose k : ℝ) * ((M + 1 : ℕ) : ℝ) =
      ((M + 1).choose k : ℝ) * ((M + 1 - k : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- The derivative of the binomial tail is the order-statistic density. -/
theorem hasDerivAt_ordCDF (N : ℕ) : ∀ d k : ℕ, k + d = N → 1 ≤ k → ∀ q : ℝ,
    HasDerivAt (fun q => ordCDF N k q)
      ((N : ℝ) * ((N - 1).choose (k - 1) : ℝ) * q ^ (k - 1) * (1 - q) ^ (N - k)) q := by
  intro d
  induction d with
  | zero =>
    intro k hk hk1 q
    have hkN : k = N := by omega
    subst hkN
    have hf : (fun q => ordCDF k k q) = fun q => q ^ k := funext (ordCDF_top k)
    rw [hf]
    refine (hasDerivAt_pow k q).congr_deriv ?_
    simp
  | succ d ih =>
    intro k hk hk1 q
    have hkN : k ≤ N := by omega
    have hf : (fun q => ordCDF N k q) = fun q =>
        ordCDF N (k + 1) q + (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k) :=
      funext (ordCDF_succ N k hkN)
    rw [hf]
    have h1 := ih (k + 1) (by omega) (by omega) q
    have ha := (hasDerivAt_pow k q).const_mul (N.choose k : ℝ)
    have hb := ((hasDerivAt_id' q).const_sub 1).pow (N - k)
    refine (h1.add (ha.mul hb)).congr_deriv ?_
    have e1 := choose_id1 N k hk1 hkN
    have e2 := choose_id2 N k (by omega) hkN
    have hpow : N - (k + 1) = N - k - 1 := by omega
    simp only [Nat.add_sub_cancel, hpow, Pi.pow_apply]
    linear_combination (q ^ (k - 1) * (1 - q) ^ (N - k)) * e1 -
      (q ^ k * (1 - q) ^ (N - k - 1)) * e2

theorem hasDerivAt_F (M : AbilityModel) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt M.F (M.f y) y := by
  have hint : IntervalIntegrable M.f volume 0 y :=
    intervalIntegrable_f M ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2.le⟩
  have hcont : ContinuousOn M.f (Ioo (0 : ℝ) 1) := M.hf.mono Ioo_subset_Icc_self
  have hmeas := hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy (μ := volume)
  have hca : ContinuousAt M.f y := hcont.continuousAt (isOpen_Ioo.mem_nhds hy)
  have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
  exact M.hF x ⟨hx.1.le, hx.2.le⟩

theorem ordCDF_at_one (N k : ℕ) (hkN : k ≤ N) : ordCDF N k 1 = 1 := by
  unfold ordCDF
  rw [Finset.sum_eq_single N]
  · simp
  · intro i hi hiN
    rw [Finset.mem_Icc] at hi
    have : 0 < N - i := by omega
    simp [zero_pow this.ne']
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hkN, le_rfl⟩) h

theorem ordCDF_at_zero (N k : ℕ) (hk : 1 ≤ k) : ordCDF N k 0 = 0 := by
  unfold ordCDF
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Icc] at hi
  simp [zero_pow (show i ≠ 0 by omega)]

theorem F_zero (M : AbilityModel) : M.F 0 = 0 := by
  rw [M.hF 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]

/-- Each order-statistic density integrates to one over `[0,1]`. -/
theorem integral_ordPDF (M : AbilityModel) (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ y in (0 : ℝ)..1, ordPDF N k M.F M.f y = 1 := by
  have hcont : ContinuousOn (fun y => ordCDF N k (M.F y)) (Icc (0 : ℝ) 1) :=
    (continuous_ordCDF N k).comp_continuousOn (continuousOn_F M)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont]
  · simp only [M.hF1, F_zero M, ordCDF_at_one N k hkN, ordCDF_at_zero N k hk1, sub_zero]
  · intro y hy
    have h := (hasDerivAt_ordCDF N (N - k) k (by omega) hk1 (M.F y)).comp y (hasDerivAt_F M hy)
    refine h.congr_deriv ?_
    unfold ordPDF; ring
  · exact intervalIntegrable_of_Icc' (continuousOn_ordPDF' M N k)
  where
    intervalIntegrable_of_Icc' {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
        IntervalIntegrable g volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le zero_le_one]
    continuousOn_ordPDF' (M : AbilityModel) (N k : ℕ) :
        ContinuousOn (fun y => ordPDF N k M.F M.f y) (Icc (0 : ℝ) 1) := by
      unfold ordPDF
      have hF := continuousOn_F M
      exact ((((continuousOn_const.mul continuousOn_const).mul (hF.pow _)).mul
        ((continuousOn_const.sub hF).pow _)).mul M.hf)

end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

/-- The marginal value of the `j`-th reward differential with costless entry. -/
noncomputable def cval (M : AbilityModel) (j : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, y * ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n)

theorem continuousOn_w (M : AbilityModel) :
    ContinuousOn (fun y => 1 - M.F y ^ M.n) (Icc (0 : ℝ) 1) :=
  continuousOn_const.sub ((continuousOn_F M).pow _)

theorem iI01 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable g volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le zero_le_one]

theorem bestExpected_zero (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) :
    bestExpected M r 0 = ∑ j ∈ Finset.Icc 1 (M.n - 1), (r j - r (j + 1)) * cval M j := by
  rw [bestExpected_eq M budget r hr 0, amin_zero M budget r hr,
    ← intervalIntegral.integral_of_le zero_le_one]
  unfold rho
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    unfold cval
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext y; ring
  · intro j _
    apply iI01
    exact (continuousOn_const.mul (continuousOn_id.mul (continuousOn_ordPDF M _ _))).mul
      (continuousOn_w M)

theorem w_mem (M : AbilityModel) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - M.F y ^ M.n ∧ 1 - M.F y ^ M.n ≤ 1 := by
  have h0 := F_nonneg M hy
  have h1 := F_le_one M hy
  constructor
  · have : M.F y ^ M.n ≤ 1 := pow_le_one₀ h0 h1
    linarith
  · have : 0 ≤ M.F y ^ M.n := pow_nonneg h0 _
    linarith

/-- `∫ (1 - F^n) g_1 = n / (2n-1)`. -/
theorem integral_w_g1 (M : AbilityModel) :
    ∫ y in (0 : ℝ)..1, ordPDF (M.n - 1) (M.n - 1) M.F M.f y * (1 - M.F y ^ M.n) =
      1 - ((M.n - 1 : ℕ) : ℝ) / ((M.n - 1 + M.n : ℕ) : ℝ) := by
  have hn2 := M.hn
  set N := M.n - 1 with hN
  have hn : M.n = N + 1 := by omega
  set G : ℝ → ℝ := fun y => M.F y ^ N - (N : ℝ) / ((N + M.n : ℕ) : ℝ) * M.F y ^ (N + M.n)
    with hG
  have hcont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    have hF := continuousOn_F M
    exact (hF.pow _).sub (continuousOn_const.mul (hF.pow _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont]
  · simp only [hG, M.hF1, F_zero M, one_pow]
    rw [zero_pow (by omega), zero_pow (by omega)]
    ring
  · intro y hy
    have hd := hasDerivAt_F M hy
    have h1 := hd.pow N
    have h2 := (hd.pow (N + M.n)).const_mul ((N : ℝ) / ((N + M.n : ℕ) : ℝ))
    refine (h1.sub h2).congr_deriv ?_
    unfold ordPDF
    have hNn : ((N + M.n : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N + M.n := by omega
      exact_mod_cast this.ne'
    have e : ((N + M.n : ℕ) : ℝ) = N + M.n := by push_cast; ring
    rw [show N + M.n - 1 = (N - 1) + M.n by omega, pow_add]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    field_simp
  · apply iI01
    exact (continuousOn_ordPDF M _ _).mul (continuousOn_w M)

theorem kappa_mono {j : ℕ} {C q q' : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ 1) :
    (j : ℝ) * q ^ (j - 1) - C * (1 - q) ^ (j - 1) ≤
      (j : ℝ) * q' ^ (j - 1) - C * (1 - q') ^ (j - 1) := by
  have h1 : q ^ (j - 1) ≤ q' ^ (j - 1) := pow_le_pow_left₀ hq hqq _
  have h2 : (1 - q') ^ (j - 1) ≤ (1 - q) ^ (j - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left h1 hj, mul_le_mul_of_nonneg_left h2 hC]

/-- Single-crossing comparison. -/
theorem single_crossing {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) {y0 : ℝ}
    (hneg : ∀ y ∈ Icc (0 : ℝ) 1, y ≤ y0 → φ y ≤ 0)
    (hpos : ∀ y ∈ Icc (0 : ℝ) 1, y0 ≤ y → 0 ≤ φ y) :
    y0 * ∫ y in (0 : ℝ)..1, φ y ≤ ∫ y in (0 : ℝ)..1, y * φ y := by
  have hi1 : IntervalIntegrable φ volume 0 1 := iI01 hφ
  have hi2 : IntervalIntegrable (fun y => y * φ y) volume 0 1 := iI01 (continuousOn_id.mul hφ)
  rw [← intervalIntegral.integral_const_mul, ← sub_nonneg,
    ← intervalIntegral.integral_sub hi2 (hi1.const_mul y0)]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro y hy
  by_cases h : y ≤ y0
  · have := hneg y hy h; nlinarith
  · push_neg at h
    have := hpos y hy h.le; nlinarith

theorem cval_lt (M : AbilityModel) (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ M.n - 1) :
    cval M j < j * cval M 1 := by
  set N := M.n - 1 with hN
  set k := M.n - j with hk
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N := by omega
  set C : ℝ := ((N - 1).choose (k - 1) : ℝ) with hC
  have hCpos : 1 ≤ C := by
    have := Nat.choose_pos (show k - 1 ≤ N - 1 by omega)
    rw [hC]; exact_mod_cast this
  set g1 : ℝ → ℝ := fun y => ordPDF N N M.F M.f y with hg1
  set gj : ℝ → ℝ := fun y => ordPDF N k M.F M.f y with hgj
  set w : ℝ → ℝ := fun y => 1 - M.F y ^ M.n with hw
  set φ : ℝ → ℝ := fun y => w y * ((j : ℝ) * g1 y - gj y) with hφ
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuousOn_w M).mul ((continuousOn_const.mul (continuousOn_ordPDF M _ _)).sub
      (continuousOn_ordPDF M _ _))
  -- factorization of `φ`
  set κ : ℝ → ℝ := fun q => (j : ℝ) * q ^ (j - 1) - C * (1 - q) ^ (j - 1) with hκ
  have hfac : ∀ y, φ y = w y * (M.f y * (N * M.F y ^ (k - 1))) * κ (M.F y) := by
    intro y
    have e2 : N - k = j - 1 := by omega
    have hsplit : M.F y ^ (N - 1) = M.F y ^ (k - 1) * M.F y ^ (j - 1) := by
      rw [← pow_add]; congr 1; omega
    simp only [hφ, hg1, hgj, hκ, ordPDF, Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one,
      mul_one]
    rw [e2, hsplit, hC]
    ring
  have hκc : ContinuousOn (fun y => κ (M.F y)) (Icc (0 : ℝ) 1) := by
    simp only [hκ]
    have hF := continuousOn_F M
    exact (continuousOn_const.mul (hF.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub hF).pow _))
  have hκ0 : κ (M.F 0) = -C := by
    simp only [hκ, F_zero M]
    rw [zero_pow (by omega)]; simp
  have hκ1 : κ (M.F 1) = j := by
    simp only [hκ, M.hF1]
    rw [sub_self, zero_pow (by omega)]; simp
  obtain ⟨y0, hy0I, hy0⟩ : ∃ y0 ∈ Icc (0 : ℝ) 1, κ (M.F y0) = 0 := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hκc
    have hmem : (0 : ℝ) ∈ Icc (κ (M.F 0)) (κ (M.F 1)) := by
      rw [hκ0, hκ1]; constructor <;> [linarith; positivity]
    exact this hmem
  have hy0pos : 0 < y0 := by
    rcases eq_or_lt_of_le hy0I.1 with h | h
    · rw [← h, hκ0] at hy0; linarith
    · exact h
  have hpre : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ w y * (M.f y * (N * M.F y ^ (k - 1))) := by
    intro y hy
    have := (w_mem M hy).1
    have := (M.hpos y hy).le
    have := pow_nonneg (F_nonneg M hy) (k - 1)
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  have hneg : ∀ y ∈ Icc (0 : ℝ) 1, y ≤ y0 → φ y ≤ 0 := by
    intro y hy hyy
    rw [hfac]
    have : κ (M.F y) ≤ 0 := by
      rw [← hy0]
      exact kappa_mono (by linarith) (F_nonneg M hy) (F_mono M hy hy0I hyy) (F_le_one M hy0I)
    exact mul_nonpos_of_nonneg_of_nonpos (hpre y hy) this
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1, y0 ≤ y → 0 ≤ φ y := by
    intro y hy hyy
    rw [hfac]
    have : 0 ≤ κ (M.F y) := by
      rw [← hy0]
      exact kappa_mono (by linarith) (F_nonneg M hy0I) (F_mono M hy0I hy hyy) (F_le_one M hy)
    exact mul_nonneg (hpre y hy) this
  have hsc := single_crossing hφc hneg hpos
  -- `∫ φ > 0`
  have hig1 : IntervalIntegrable (fun y => g1 y * w y) volume 0 1 :=
    iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))
  have higj : IntervalIntegrable (fun y => gj y * w y) volume 0 1 :=
    iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))
  have hint_phi : ∫ y in (0 : ℝ)..1, φ y =
      j * (∫ y in (0 : ℝ)..1, g1 y * w y) - ∫ y in (0 : ℝ)..1, gj y * w y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hig1.const_mul _) higj]
    congr 1; ext y; simp only [hφ]; ring
  have hg1w : ∫ y in (0 : ℝ)..1, g1 y * w y = 1 - (N : ℝ) / ((N + M.n : ℕ) : ℝ) := by
    simp only [hg1, hw]; exact integral_w_g1 M
  have hgjw : ∫ y in (0 : ℝ)..1, gj y * w y ≤ 1 := by
    refine le_trans ?_ (integral_ordPDF M N k hk1 hkN).le
    apply intervalIntegral.integral_mono_on zero_le_one higj
      (iI01 (continuousOn_ordPDF M N k))
    intro y hy
    have h0 := ordPDF_nonneg M N k hy
    have := (w_mem M hy).2
    simp only [hgj, hw]
    nlinarith
  have hfrac : (N : ℝ) / ((N + M.n : ℕ) : ℝ) < 1 / 2 := by
    have hpos' : (0 : ℝ) < ((N + M.n : ℕ) : ℝ) := by
      have : 0 < N + M.n := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hpos']
    have : ((N + M.n : ℕ) : ℝ) = N + M.n := by push_cast; ring
    rw [this]
    have : (M.n : ℝ) = N + 1 := by
      have : M.n = N + 1 := by omega
      rw [this]; push_cast; ring
    rw [this]; linarith
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hphipos : 0 < ∫ y in (0 : ℝ)..1, φ y := by
    rw [hint_phi, hg1w]
    nlinarith
  -- conclude
  have hlin : ∫ y in (0 : ℝ)..1, y * φ y = j * cval M 1 - cval M j := by
    unfold cval
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1; ext y; simp only [hφ, hg1, hgj, hw]
      rw [show M.n - 1 = N from rfl, show M.n - j = k from rfl]; ring
    · exact (iI01 ((continuousOn_id.mul (continuousOn_ordPDF M _ _)).mul
        (continuousOn_w M))).const_mul _
    · exact iI01 ((continuousOn_id.mul (continuousOn_ordPDF M _ _)).mul (continuousOn_w M))
  have := mul_pos hy0pos hphipos
  linarith

theorem cval_one_pos (M : AbilityModel) : 0 < cval M 1 := by
  unfold cval
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ zero_lt_one
  · exact iI01 ((continuousOn_id.mul (continuousOn_ordPDF M _ _)).mul (continuousOn_w M))
  · intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy.1
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hw : 0 < 1 - M.F y ^ M.n := by
      have : M.F y ^ M.n < 1 := pow_lt_one₀ hFy.le hFy1 (by have := M.hn; omega)
      linarith
    have hg : 0 < ordPDF (M.n - 1) (M.n - 1) M.F M.f y := by
      unfold ordPDF
      have hN : (0 : ℝ) < ((M.n - 1 : ℕ) : ℝ) := by
        have : 0 < M.n - 1 := by have := M.hn; omega
        exact_mod_cast this
      have := M.hpos y hyI
      have := Nat.choose_pos (le_refl (M.n - 1 - 1))
      have hc : (0 : ℝ) < ((M.n - 1 - 1).choose (M.n - 1 - 1) : ℝ) := by exact_mod_cast this
      have : 0 < 1 - M.F y := by linarith
      positivity
    have := hy.1
    positivity

end InnovContest.Rewards


open MeasureTheory Set

namespace InnovContest.Rewards

theorem bestExpected_zero_wta (M : AbilityModel) (budget : ℝ) (hb : 0 ≤ budget) :
    bestExpected M (equalSplit budget 1) 0 = budget * cval M 1 := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  rw [bestExpected_zero M budget _ (equalSplit_feasible M.n budget hb 1 le_rfl hn1)]
  rw [Finset.sum_eq_single 1]
  · simp [equalSplit]
  · intro j hj hj1
    rw [Finset.mem_Icc] at hj
    have : equalSplit budget 1 j - equalSplit budget 1 (j + 1) = 0 := by
      unfold equalSplit; rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := M.hn; omega⟩) h

/-- Feasible allocations with no differentials at ranks `2,…,n` and full budget are WTA. -/
theorem eq_wta_of (n : ℕ) (hn : 2 ≤ n) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible n budget r)
    (hδ : ∀ j, 2 ≤ j → j ≤ n → r j - r (j + 1) = 0)
    (hT : ∑ j ∈ Finset.Icc 1 n, r j = budget) : r = equalSplit budget 1 := by
  have hz : ∀ d, d ≤ n - 1 → r (n + 1 - d) = 0 := by
    intro d
    induction d with
    | zero => intro _; exact hr.2.2.1 (n + 1) (by omega)
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hδ (n + 1 - (d + 1)) (by omega) (by omega)
      have : n + 1 - (d + 1) + 1 = n + 1 - d := by omega
      rw [this, h1] at h2
      linarith
  have hz2 : ∀ j, 2 ≤ j → r j = 0 := by
    intro j hj
    by_cases hjn : n < j
    · exact hr.2.2.1 j hjn
    · have := hz (n + 1 - j) (by omega)
      rwa [show n + 1 - (n + 1 - j) = j by omega] at this
  have hr1 : r 1 = budget := by
    rw [← hT]
    rw [Finset.sum_eq_single 1]
    · intro j hj hj1
      rw [Finset.mem_Icc] at hj
      exact hz2 j (by omega)
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
  funext j
  unfold equalSplit
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · rw [if_neg (by omega)]; exact hr.1
    · rw [if_pos ⟨le_rfl, le_rfl⟩, hr1]; simp
  · rw [if_neg (by omega)]; exact hz2 j h

end InnovContest.Rewards



open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

theorem ordCDF_monotoneOn (N k : ℕ) : MonotoneOn (fun q => ordCDF N k q) (Icc (0 : ℝ) 1) := by
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_ordCDF N k).continuousOn
    · intro q _
      exact (hasDerivAt_ordCDF N (N - k) k (by omega) hk.1 q).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [interior_Icc] at hq
      rw [(hasDerivAt_ordCDF N (N - k) k (by omega) hk.1 q).deriv]
      have : 0 ≤ 1 - q := by linarith [hq.2]
      have := hq.1.le
      positivity
  · intro a _ b _ _
    rcases Nat.eq_zero_or_pos k with h | h
    · simp only [h, ordCDF_zero]; exact le_rfl
    · have hkN : N < k := by omega
      have he : ∀ q : ℝ, ordCDF N k q = 0 := by
        intro q; unfold ordCDF
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp only [he]; exact le_rfl

/-- The density of the highest ability. -/
noncomputable def dFn (M : AbilityModel) (y : ℝ) : ℝ := M.n * M.F y ^ (M.n - 1) * M.f y

theorem continuousOn_dFn (M : AbilityModel) : ContinuousOn (dFn M) (Icc (0 : ℝ) 1) := by
  unfold dFn
  exact (continuousOn_const.mul ((continuousOn_F M).pow _)).mul M.hf

theorem dFn_nonneg (M : AbilityModel) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ dFn M y := by
  unfold dFn
  have := F_nonneg M hy
  have := (M.hpos y hy).le
  positivity

theorem hasDerivAt_Fpow (M : AbilityModel) (m : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => M.F y ^ m) (m * M.F y ^ (m - 1) * M.f y) y := by
  have := (hasDerivAt_F M hy).pow m
  refine this.congr_deriv ?_
  ring

theorem integral_dFn (M : AbilityModel) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ y in s..1, dFn M y = 1 - M.F s ^ M.n := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (f := fun y => M.F y ^ M.n)]
  · simp [M.hF1]
  · exact ((continuousOn_F M).pow _).mono (Icc_subset_Icc hs.1 le_rfl)
  · intro y hy
    exact hasDerivAt_Fpow M M.n ⟨hs.1.trans_lt hy.1, hy.2⟩
  · exact intervalIntegrable_of_Icc (continuousOn_dFn M) hs ⟨zero_le_one, le_rfl⟩

theorem integral_Fpow_dFn (M : AbilityModel) :
    ∫ y in (0 : ℝ)..1, M.F y ^ (M.n - 1) * dFn M y = (M.n : ℝ) / (2 * M.n - 1) := by
  have hn2 := M.hn
  have hden : (2 * (M.n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ M.n := by exact_mod_cast hn2
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun y => (M.n : ℝ) / (2 * M.n - 1) * M.F y ^ (2 * M.n - 1))]
  · simp only [M.hF1, F_zero M, one_pow, mul_one]
    rw [zero_pow (by omega)]; ring
  · exact continuousOn_const.mul ((continuousOn_F M).pow _)
  · intro y hy
    have h := (hasDerivAt_Fpow M (2 * M.n - 1) hy).const_mul ((M.n : ℝ) / (2 * M.n - 1))
    refine h.congr_deriv ?_
    unfold dFn
    have hc : ((2 * M.n - 1 : ℕ) : ℝ) = 2 * M.n - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc, show 2 * M.n - 1 - 1 = (M.n - 1) + (M.n - 1) by omega, pow_add]
    have hden2 : (M.n : ℝ) * 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ M.n := by exact_mod_cast hn2
      linarith
    field_simp
  · exact intervalIntegrable_of_Icc (((continuousOn_F M).pow _).mul (continuousOn_dFn M))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Integration by parts: `∫_s^1 g_j (1-F^n) = ∫_s^1 (H_j - H_j(s)) dF^n`. -/
theorem byparts_aj (M : AbilityModel) (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ y in s..1, ordPDF N k M.F M.f y * (1 - M.F y ^ M.n) =
      ∫ y in s..1, (ordCDF N k (M.F y) - ordCDF N k (M.F s)) * dFn M y := by
  have hcH : ContinuousOn (fun y => ordCDF N k (M.F y)) (Icc (0 : ℝ) 1) :=
    (continuous_ordCDF N k).comp_continuousOn (continuousOn_F M)
  set G : ℝ → ℝ := fun y => (ordCDF N k (M.F y) - ordCDF N k (M.F s)) * (1 - M.F y ^ M.n)
    with hG
  have hGc : ContinuousOn G (Icc s 1) :=
    ((hcH.sub continuousOn_const).mul (continuousOn_w M)).mono (Icc_subset_Icc hs.1 le_rfl)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hGc
    (f' := fun y => ordPDF N k M.F M.f y * (1 - M.F y ^ M.n) -
      (ordCDF N k (M.F y) - ordCDF N k (M.F s)) * dFn M y)
    (by
      intro y hy
      have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hy.1, hy.2⟩
      have h1 := (hasDerivAt_ordCDF N (N - k) k (by omega) hk1 (M.F y)).comp y (hasDerivAt_F M hy')
      have h2 := hasDerivAt_Fpow M M.n hy'
      have := (h1.sub_const (ordCDF N k (M.F s))).mul (h2.const_sub 1)
      refine this.congr_deriv ?_
      simp only [Function.comp_apply]
      unfold ordPDF dFn; ring)
    (by
      apply intervalIntegrable_of_Icc _ hs ⟨zero_le_one, le_rfl⟩
      exact ((continuousOn_ordPDF M N k).mul (continuousOn_w M)).sub
        ((hcH.sub continuousOn_const).mul (continuousOn_dFn M)))
  have hG1 : G 1 = 0 := by simp [hG, M.hF1]
  have hGs : G s = 0 := by simp [hG]
  rw [hG1, hGs, sub_zero] at hFTC
  rw [intervalIntegral.integral_sub] at hFTC
  · linarith
  · apply intervalIntegrable_of_Icc _ hs ⟨zero_le_one, le_rfl⟩
    exact (continuousOn_ordPDF M N k).mul (continuousOn_w M)
  · apply intervalIntegrable_of_Icc _ hs ⟨zero_le_one, le_rfl⟩
    exact (hcH.sub continuousOn_const).mul (continuousOn_dFn M)

/-- Layer-cake representation: `∫_α^1 y φ = ∫_0^1 ∫_{max(t,α)}^1 φ dt`. -/
theorem layer_cake {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ∫ y in α..1, y * φ y = ∫ t in (0 : ℝ)..1, ∫ y in (max t α)..1, φ y := by
  have hI : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable φ volume a b := fun ha hb => intervalIntegrable_of_Icc hφ ha hb
  -- the inner integral as a function of the lower limit
  set P : ℝ → ℝ := fun t => ∫ y in t..1, φ y with hP
  have hPc : ContinuousOn P (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := φ) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hφ.integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  have hcont_outer : ContinuousOn (fun t => P (max t α)) (Icc (0 : ℝ) 1) := by
    apply hPc.comp (continuous_id.max continuous_const).continuousOn
    intro t ht
    exact ⟨le_max_of_le_right hα.1, max_le ht.2 hα.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Icc hcont_outer ⟨le_rfl, zero_le_one⟩ hα)
    (intervalIntegrable_of_Icc hcont_outer hα ⟨zero_le_one, le_rfl⟩)
  simp only [hP] at hsplit
  rw [← hsplit]
  -- on `[0, α]` the inner integral is constant
  have h1 : ∫ t in (0 : ℝ)..α, ∫ y in (max t α)..1, φ y = α * ∫ y in α..1, φ y := by
    rw [intervalIntegral.integral_congr (g := fun _ => ∫ y in α..1, φ y)]
    · simp
    · intro t ht
      rw [uIcc_of_le hα.1] at ht
      simp only [max_eq_right ht.2]
  -- on `[α, 1]` integrate by parts
  have h2 : ∫ t in α..1, ∫ y in (max t α)..1, φ y = ∫ y in α..1, (y - α) * φ y := by
    rw [intervalIntegral.integral_congr (g := P)]
    swap
    · intro t ht
      rw [uIcc_of_le hα.2] at ht
      simp only [hP, max_eq_left ht.1]
    set G : ℝ → ℝ := fun t => (t - α) * P t with hG
    have hGc : ContinuousOn G (Icc α 1) :=
      ((continuous_id.sub continuous_const).continuousOn.mul hPc).mono
        (Icc_subset_Icc hα.1 le_rfl)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hα.2 hGc
      (f' := fun t => P t - (t - α) * φ t)
      (by
        intro t ht
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans_lt ht.1, ht.2⟩
        have hcont : ContinuousOn φ (Ioo (0 : ℝ) 1) := hφ.mono Ioo_subset_Icc_self
        have hmeas := hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht' (μ := volume)
        have hca : ContinuousAt φ t := hcont.continuousAt (isOpen_Ioo.mem_nhds ht')
        have hd := intervalIntegral.integral_hasDerivAt_left
          (hI ⟨ht'.1.le, ht'.2.le⟩ ⟨zero_le_one, le_rfl⟩) hmeas hca
        have := ((hasDerivAt_id t).sub_const α).mul hd
        refine this.congr_deriv ?_
        simp only [hP, id]; ring)
      (by
        apply intervalIntegrable_of_Icc _ hα ⟨zero_le_one, le_rfl⟩
        exact hPc.sub ((continuous_id.sub continuous_const).continuousOn.mul hφ))
    have hG1 : G 1 = 0 := by simp [hG, hP]
    have hGα : G α = 0 := by simp [hG]
    rw [hG1, hGα, sub_zero, intervalIntegral.integral_sub] at hFTC
    · linarith
    · exact intervalIntegrable_of_Icc hPc hα ⟨zero_le_one, le_rfl⟩
    · exact intervalIntegrable_of_Icc ((continuous_id.sub continuous_const).continuousOn.mul hφ)
        hα ⟨zero_le_one, le_rfl⟩
  rw [h1, h2]
  have : ∫ y in α..1, (y - α) * φ y = (∫ y in α..1, y * φ y) - α * ∫ y in α..1, φ y := by
    have e : ∫ y in α..1, (y - α) * φ y = ∫ y in α..1, (y * φ y - α * φ y) := by
      congr 1; ext y; ring
    rw [e, intervalIntegral.integral_sub
      (intervalIntegrable_of_Icc (g := fun y => y * φ y) (continuousOn_id.mul hφ) hα
        ⟨zero_le_one, le_rfl⟩)
      ((hI hα ⟨zero_le_one, le_rfl⟩).const_mul α), intervalIntegral.integral_const_mul]
  rw [this]; ring

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

/-- The tail integral `a_j(s) = ∫_s^1 g_j (1 - F^n)`. -/
noncomputable def aj (M : AbilityModel) (j : ℕ) (s : ℝ) : ℝ :=
  ∫ y in s..1, ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n)

theorem aj_gap (M : AbilityModel) (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ M.n - 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1) :
    aj M j s < j * aj M 1 s := by
  set N := M.n - 1 with hN
  set k := M.n - j with hk
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N := by omega
  set C : ℝ := ((N - 1).choose (k - 1) : ℝ) with hC
  have hCpos : 1 ≤ C := by
    have := Nat.choose_pos (show k - 1 ≤ N - 1 by omega)
    rw [hC]; exact_mod_cast this
  set g1 : ℝ → ℝ := fun y => ordPDF N N M.F M.f y with hg1
  set gj : ℝ → ℝ := fun y => ordPDF N k M.F M.f y with hgj
  set w : ℝ → ℝ := fun y => 1 - M.F y ^ M.n with hw
  set φ : ℝ → ℝ := fun y => w y * ((j : ℝ) * g1 y - gj y) with hφ
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuousOn_w M).mul ((continuousOn_const.mul (continuousOn_ordPDF M _ _)).sub
      (continuousOn_ordPDF M _ _))
  -- factorization of `φ`
  set κ : ℝ → ℝ := fun q => (j : ℝ) * q ^ (j - 1) - C * (1 - q) ^ (j - 1) with hκ
  have hfac : ∀ y, φ y = w y * (M.f y * (N * M.F y ^ (k - 1))) * κ (M.F y) := by
    intro y
    have e2 : N - k = j - 1 := by omega
    have hsplit : M.F y ^ (N - 1) = M.F y ^ (k - 1) * M.F y ^ (j - 1) := by
      rw [← pow_add]; congr 1; omega
    simp only [hφ, hg1, hgj, hκ, ordPDF, Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one,
      mul_one]
    rw [e2, hsplit, hC]
    ring
  have hκc : ContinuousOn (fun y => κ (M.F y)) (Icc (0 : ℝ) 1) := by
    simp only [hκ]
    have hF := continuousOn_F M
    exact (continuousOn_const.mul (hF.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub hF).pow _))
  have hκ0 : κ (M.F 0) = -C := by
    simp only [hκ, F_zero M]
    rw [zero_pow (by omega)]; simp
  have hκ1 : κ (M.F 1) = j := by
    simp only [hκ, M.hF1]
    rw [sub_self, zero_pow (by omega)]; simp
  obtain ⟨y0, hy0I, hy0⟩ : ∃ y0 ∈ Icc (0 : ℝ) 1, κ (M.F y0) = 0 := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hκc
    have hmem : (0 : ℝ) ∈ Icc (κ (M.F 0)) (κ (M.F 1)) := by
      rw [hκ0, hκ1]; constructor <;> [linarith; positivity]
    exact this hmem
  have hy0pos : 0 < y0 := by
    rcases eq_or_lt_of_le hy0I.1 with h | h
    · rw [← h, hκ0] at hy0; linarith
    · exact h
  have hpre : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ w y * (M.f y * (N * M.F y ^ (k - 1))) := by
    intro y hy
    have := (w_mem M hy).1
    have := (M.hpos y hy).le
    have := pow_nonneg (F_nonneg M hy) (k - 1)
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  have hneg : ∀ y ∈ Icc (0 : ℝ) 1, y ≤ y0 → φ y ≤ 0 := by
    intro y hy hyy
    rw [hfac]
    have : κ (M.F y) ≤ 0 := by
      rw [← hy0]
      exact kappa_mono (by linarith) (F_nonneg M hy) (F_mono M hy hy0I hyy) (F_le_one M hy0I)
    exact mul_nonpos_of_nonneg_of_nonpos (hpre y hy) this
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1, y0 ≤ y → 0 ≤ φ y := by
    intro y hy hyy
    rw [hfac]
    have : 0 ≤ κ (M.F y) := by
      rw [← hy0]
      exact kappa_mono (by linarith) (F_nonneg M hy0I) (F_mono M hy0I hy hyy) (F_le_one M hy)
    exact mul_nonneg (hpre y hy) this
  have hsc := single_crossing hφc hneg hpos
  -- `∫ φ > 0`
  have hig1 : IntervalIntegrable (fun y => g1 y * w y) volume 0 1 :=
    iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))
  have higj : IntervalIntegrable (fun y => gj y * w y) volume 0 1 :=
    iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))
  have hint_phi : ∫ y in (0 : ℝ)..1, φ y =
      j * (∫ y in (0 : ℝ)..1, g1 y * w y) - ∫ y in (0 : ℝ)..1, gj y * w y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hig1.const_mul _) higj]
    congr 1; ext y; simp only [hφ]; ring
  have hg1w : ∫ y in (0 : ℝ)..1, g1 y * w y = 1 - (N : ℝ) / ((N + M.n : ℕ) : ℝ) := by
    simp only [hg1, hw]; exact integral_w_g1 M
  have hgjw : ∫ y in (0 : ℝ)..1, gj y * w y ≤ 1 := by
    refine le_trans ?_ (integral_ordPDF M N k hk1 hkN).le
    apply intervalIntegral.integral_mono_on zero_le_one higj
      (iI01 (continuousOn_ordPDF M N k))
    intro y hy
    have h0 := ordPDF_nonneg M N k hy
    have := (w_mem M hy).2
    simp only [hgj, hw]
    nlinarith
  have hfrac : (N : ℝ) / ((N + M.n : ℕ) : ℝ) < 1 / 2 := by
    have hpos' : (0 : ℝ) < ((N + M.n : ℕ) : ℝ) := by
      have : 0 < N + M.n := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hpos']
    have : ((N + M.n : ℕ) : ℝ) = N + M.n := by push_cast; ring
    rw [this]
    have : (M.n : ℝ) = N + 1 := by
      have : M.n = N + 1 := by omega
      rw [this]; push_cast; ring
    rw [this]; linarith
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hphipos : 0 < ∫ y in (0 : ℝ)..1, φ y := by
    rw [hint_phi, hg1w]
    nlinarith
  -- strict positivity of the tail integral of `φ`
  have hκstrict : ∀ y ∈ Icc (0 : ℝ) 1, y0 < y → 0 < κ (M.F y) := by
    intro y hy hyy
    have hFlt := F_strictMono M hy0I hy hyy
    have hq0 := F_nonneg M hy0I
    have hq1 := F_le_one M hy
    have h1 : M.F y0 ^ (j - 1) < M.F y ^ (j - 1) := pow_lt_pow_left₀ hFlt hq0 (by omega)
    have h2 : (1 - M.F y) ^ (j - 1) ≤ (1 - M.F y0) ^ (j - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have : κ (M.F y0) < κ (M.F y) := by
      simp only [hκ]
      nlinarith [mul_lt_mul_of_pos_left h1 hj0, mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ C)]
    linarith
  have hφpos : ∀ y ∈ Ioo (0 : ℝ) 1, y0 < y → 0 < φ y := by
    intro y hy hyy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    rw [hfac]
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy.1
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hwy : 0 < w y := by
      simp only [hw]
      have : M.F y ^ M.n < 1 := pow_lt_one₀ hFy.le hFy1 (by omega)
      linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have := M.hpos y hyI
    have := hκstrict y hyI hyy
    have : 0 < M.F y ^ (k - 1) := pow_pos hFy _
    positivity
  have hlin : ∫ y in s..1, φ y = j * aj M 1 s - aj M j s := by
    unfold aj
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1; ext y; simp only [hφ, hg1, hgj, hw]
      rw [show M.n - 1 = N from rfl, show M.n - j = k from rfl]; ring
    · exact (intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul
        (continuousOn_w M)) hs ⟨zero_le_one, le_rfl⟩).const_mul _
    · exact intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)) hs
        ⟨zero_le_one, le_rfl⟩
  have hpos_tail : 0 < ∫ y in s..1, φ y := by
    by_cases hsy : s ≤ y0
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Icc hφc ⟨le_rfl, zero_le_one⟩ hs)
        (intervalIntegrable_of_Icc hφc hs ⟨zero_le_one, le_rfl⟩)
      have hle : ∫ y in (0 : ℝ)..s, φ y ≤ 0 := by
        have := intervalIntegral.integral_mono_on hs.1
          (intervalIntegrable_of_Icc hφc ⟨le_rfl, zero_le_one⟩ hs)
          (intervalIntegrable_const (c := (0 : ℝ)))
          (fun y hy => hneg y ⟨hy.1, hy.2.trans hs.2⟩ (hy.2.trans hsy))
        simpa using this
      linarith
    · push_neg at hsy
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_of_Icc hφc hs ⟨zero_le_one, le_rfl⟩) _ hs1
      intro y hy
      exact hφpos y ⟨hs.1.trans_lt hy.1, hy.2⟩ (hsy.trans hy.1)
  linarith

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

/-- `H_j(y) = ordCDF_{n-1}(n-j, F(y))`, the probability that ability `y` is in the top `j`. -/
noncomputable def Hj (M : AbilityModel) (j : ℕ) (y : ℝ) : ℝ := ordCDF (M.n - 1) (M.n - j) (M.F y)

theorem Hj_mem (M : AbilityModel) (j : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ Hj M j y ∧ Hj M j y ≤ 1 :=
  ⟨ordCDF_nonneg _ _ (F_mem_Icc M hy), ordCDF_le_one _ _ (F_mem_Icc M hy)⟩

theorem Hj_mono (M : AbilityModel) (j : ℕ) {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) (hyy : y ≤ y') : Hj M j y ≤ Hj M j y' :=
  ordCDF_monotoneOn _ _ (F_mem_Icc M hy) (F_mem_Icc M hy') (F_mono M hy hy' hyy)

theorem Hj_one (M : AbilityModel) (y : ℝ) : Hj M 1 y = M.F y ^ (M.n - 1) := by
  unfold Hj; exact ordCDF_top _ _

theorem Hj_n (M : AbilityModel) (y : ℝ) : Hj M M.n y = 1 := by
  unfold Hj; rw [Nat.sub_self]; exact ordCDF_zero _ _

theorem continuousOn_Hj (M : AbilityModel) (j : ℕ) : ContinuousOn (Hj M j) (Icc (0 : ℝ) 1) :=
  (continuous_ordCDF _ _).comp_continuousOn (continuousOn_F M)

/-- Stop-loss dominance of `B H_j / j` by `B F^{n-1}` under the law of the top ability. -/
theorem stop_loss (M : AbilityModel) (B cp : ℝ) (hB : 0 < B) (j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ M.n) :
    ∫ y in (0 : ℝ)..1, max (B * Hj M j y / j - cp) 0 * dFn M y ≤
      ∫ y in (0 : ℝ)..1, max (B * M.F y ^ (M.n - 1) - cp) 0 * dFn M y := by
  have hn2 := M.hn
  have hcI : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc (0 : ℝ) 1) →
      IntervalIntegrable (fun y => max (g y - cp) 0 * dFn M y) volume 0 1 := by
    intro g hg
    exact iI01 (ContinuousOn.mul (ContinuousOn.sup (ContinuousOn.sub hg continuousOn_const)
      continuousOn_const) (continuousOn_dFn M))
  have hca : ContinuousOn (fun y => B * Hj M j y / j) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_Hj M j)).div_const _
  have hcb : ContinuousOn (fun y => B * M.F y ^ (M.n - 1)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_F M).pow _)
  rcases eq_or_lt_of_le hj1 with hj | hj
  · subst hj
    apply le_of_eq
    congr 1; ext y; rw [Hj_one]; simp
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  -- dichotomy from single crossing
  have hdich : (∀ y ∈ Icc (0 : ℝ) 1, B * M.F y ^ (M.n - 1) < B * Hj M j y / j →
      B * Hj M j y / j ≤ cp) ∨
      (∀ y ∈ Icc (0 : ℝ) 1, B * Hj M j y / j < B * M.F y ^ (M.n - 1) →
      cp ≤ B * Hj M j y / j) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨y1, hy1, hb1, ha1⟩, ⟨y2, hy2, hb2, ha2⟩⟩ := hcon
    have h1 : (j : ℝ) * M.F y1 ^ (M.n - 1) < Hj M j y1 := by
      rw [lt_div_iff₀ hj0] at hb1; nlinarith
    have h2 : Hj M j y2 < (j : ℝ) * M.F y2 ^ (M.n - 1) := by
      rw [div_lt_iff₀ hj0] at hb2; nlinarith
    have hq : M.F y1 < M.F y2 := by
      by_contra hle
      push_neg at hle
      have hcr := ordCDF_cross (M.n - 1) (M.n - j) (F_nonneg M hy2) hle (F_le_one M hy1)
      have hcr' : Hj M j y1 * M.F y2 ^ (M.n - 1) ≤ Hj M j y2 * M.F y1 ^ (M.n - 1) := hcr
      have hH2 := (Hj_mem M j hy2).1
      rcases eq_or_lt_of_le (F_nonneg M hy2) with h0 | h0
      · rw [← h0, zero_pow (by omega), mul_zero] at h2
        linarith
      · have hp2 : 0 < M.F y2 ^ (M.n - 1) := pow_pos h0 _
        have hp1 : 0 < M.F y1 ^ (M.n - 1) := pow_pos (lt_of_lt_of_le h0 hle) _
        have : Hj M j y1 * M.F y2 ^ (M.n - 1) <
            (j : ℝ) * M.F y1 ^ (M.n - 1) * M.F y2 ^ (M.n - 1) := by
          calc Hj M j y1 * M.F y2 ^ (M.n - 1) ≤ Hj M j y2 * M.F y1 ^ (M.n - 1) := hcr'
            _ < (j : ℝ) * M.F y2 ^ (M.n - 1) * M.F y1 ^ (M.n - 1) :=
                mul_lt_mul_of_pos_right h2 hp1
            _ = (j : ℝ) * M.F y1 ^ (M.n - 1) * M.F y2 ^ (M.n - 1) := by ring
        have := lt_of_mul_lt_mul_right this hp2.le
        linarith
    have hmono : Hj M j y1 ≤ Hj M j y2 :=
      ordCDF_monotoneOn _ _ (F_mem_Icc M hy1) (F_mem_Icc M hy2) hq.le
    have : B * Hj M j y1 / j ≤ B * Hj M j y2 / j := by
      apply div_le_div_of_nonneg_right _ hj0.le
      exact mul_le_mul_of_nonneg_left hmono hB.le
    linarith
  rcases hdich with hc1 | hc2
  · apply intervalIntegral.integral_mono_on zero_le_one (hcI hca) (hcI hcb)
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (dFn_nonneg M hy)
    by_cases hab : B * Hj M j y / j ≤ B * M.F y ^ (M.n - 1)
    · exact max_le_max (by linarith) le_rfl
    · push_neg at hab
      have := hc1 y hy hab
      rw [max_eq_right (by linarith)]
      exact le_max_right _ _
  · -- `∫ (a - b) dF^n ≤ 0`
    have hdiff : ∫ y in (0 : ℝ)..1, (B * Hj M j y / j - B * M.F y ^ (M.n - 1)) * dFn M y ≤ 0 := by
      have e : ∫ y in (0 : ℝ)..1, (B * Hj M j y / j - B * M.F y ^ (M.n - 1)) * dFn M y =
          B / j * (∫ y in (0 : ℝ)..1, Hj M j y * dFn M y) -
            B * ∫ y in (0 : ℝ)..1, M.F y ^ (M.n - 1) * dFn M y := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub]
        · congr 1; ext y; ring
        · exact (iI01 ((continuousOn_Hj M j).mul (continuousOn_dFn M))).const_mul _
        · exact (iI01 (((continuousOn_F M).pow _).mul (continuousOn_dFn M))).const_mul _
      rw [e, integral_Fpow_dFn]
      have hH : ∫ y in (0 : ℝ)..1, Hj M j y * dFn M y ≤ 1 := by
        have h1 := integral_dFn M ⟨le_rfl, zero_le_one⟩
        rw [F_zero M, zero_pow (by omega), sub_zero] at h1
        refine le_trans ?_ (le_of_eq h1)
        apply intervalIntegral.integral_mono_on zero_le_one
          (iI01 (g := fun y => Hj M j y * dFn M y) ((continuousOn_Hj M j).mul (continuousOn_dFn M)))
          (iI01 (continuousOn_dFn M))
        intro y hy
        have := (Hj_mem M j hy).2
        have := dFn_nonneg M hy
        nlinarith
      have hn : (2 : ℝ) ≤ M.n := by exact_mod_cast hn2
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have hfrac : (1 : ℝ) / j ≤ M.n / (2 * M.n - 1) := by
        rw [div_le_div_iff₀ hj0 (by linarith)]
        nlinarith
      have hI0 : 0 ≤ ∫ y in (0 : ℝ)..1, Hj M j y * dFn M y := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro y hy
        exact mul_nonneg (Hj_mem M j hy).1 (dFn_nonneg M hy)
      have : B / j * (∫ y in (0 : ℝ)..1, Hj M j y * dFn M y) ≤ B / j := by
        have : 0 ≤ B / j := by positivity
        nlinarith
      have : B / j ≤ B * (M.n / (2 * M.n - 1)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hfrac hB.le
      linarith
    have hpt : ∀ y ∈ Icc (0 : ℝ) 1, max (B * Hj M j y / j - cp) 0 * dFn M y ≤
        max (B * M.F y ^ (M.n - 1) - cp) 0 * dFn M y +
          (B * Hj M j y / j - B * M.F y ^ (M.n - 1)) * dFn M y := by
      intro y hy
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (dFn_nonneg M hy)
      by_cases hab : B * Hj M j y / j < B * M.F y ^ (M.n - 1)
      · have := hc2 y hy hab
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · push_neg at hab
        rcases le_or_gt (B * Hj M j y / j - cp) 0 with h | h
        · rw [max_eq_right h]
          have : 0 ≤ max (B * M.F y ^ (M.n - 1) - cp) 0 := le_max_right _ _
          linarith
        · rw [max_eq_left h.le]
          have : B * M.F y ^ (M.n - 1) - cp ≤ max (B * M.F y ^ (M.n - 1) - cp) 0 :=
            le_max_left _ _
          linarith
    have hdI := iI01 (g := fun y => (B * Hj M j y / j - B * M.F y ^ (M.n - 1)) * dFn M y)
      ((hca.sub hcb).mul (continuousOn_dFn M))
    have hint := intervalIntegral.integral_mono_on zero_le_one (hcI hca)
      ((hcI hcb).add hdI) hpt
    rw [intervalIntegral.integral_add (hcI hcb) hdI] at hint
    linarith

/-- The tail integral of `H_j` against the law of the top ability. -/
noncomputable def Ij (M : AbilityModel) (j : ℕ) (s : ℝ) : ℝ := ∫ y in s..1, Hj M j y * dFn M y

/-- The participation-constrained bound `C*`. -/
theorem cstar (M : AbilityModel) (B cp : ℝ) (hB : 0 < B) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B / j * Ij M j s - cp * (1 - M.F s ^ M.n) ≤
      ∫ y in (0 : ℝ)..1, max (B * M.F y ^ (M.n - 1) - cp) 0 * dFn M y := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hca : ContinuousOn (fun y => B * Hj M j y / j) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_Hj M j)).div_const _
  have hcm : ContinuousOn (fun y => max (B * Hj M j y / j - cp) 0 * dFn M y) (Icc (0 : ℝ) 1) :=
    ContinuousOn.mul (ContinuousOn.sup (ContinuousOn.sub hca continuousOn_const)
      continuousOn_const) (continuousOn_dFn M)
  have e : B / j * Ij M j s - cp * (1 - M.F s ^ M.n) =
      ∫ y in s..1, (B * Hj M j y / j - cp) * dFn M y := by
    unfold Ij
    rw [← integral_dFn M hs, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1; ext y; ring
    · exact (intervalIntegrable_of_Icc ((continuousOn_Hj M j).mul (continuousOn_dFn M)) hs
        ⟨zero_le_one, le_rfl⟩).const_mul _
    · exact (intervalIntegrable_of_Icc (continuousOn_dFn M) hs ⟨zero_le_one, le_rfl⟩).const_mul _
  rw [e]
  refine le_trans ?_ (stop_loss M B cp hB j hj1 hjn)
  have h1 : ∫ y in s..1, (B * Hj M j y / j - cp) * dFn M y ≤
      ∫ y in s..1, max (B * Hj M j y / j - cp) 0 * dFn M y := by
    apply intervalIntegral.integral_mono_on hs.2
      (intervalIntegrable_of_Icc (((hca.sub continuousOn_const)).mul (continuousOn_dFn M)) hs
        ⟨zero_le_one, le_rfl⟩)
      (intervalIntegrable_of_Icc hcm hs ⟨zero_le_one, le_rfl⟩)
    intro y hy
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (dFn_nonneg M ⟨hs.1.trans hy.1, hy.2⟩)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Icc hcm ⟨le_rfl, zero_le_one⟩ hs)
    (intervalIntegrable_of_Icc hcm hs ⟨zero_le_one, le_rfl⟩)
  have h3 : 0 ≤ ∫ y in (0 : ℝ)..s, max (B * Hj M j y / j - cp) 0 * dFn M y := by
    apply intervalIntegral.integral_nonneg hs.1
    intro y hy
    exact mul_nonneg (le_max_right _ _) (dFn_nonneg M ⟨hy.1, hy.2.trans hs.2⟩)
  linarith

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

theorem sum_split_top (n : ℕ) (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, g j = ∑ j ∈ Finset.Icc 1 (n - 1), g j + g n := by
  have h : n = n - 1 + 1 := by omega
  conv_lhs => rw [h]
  rw [Finset.sum_Icc_succ_top (by omega), ← h]

/-- `R'` without the factor `y`. -/
noncomputable def sig (M : AbilityModel) (r : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (M.n - 1), (r j - r (j + 1)) * ordPDF (M.n - 1) (M.n - j) M.F M.f y

theorem rho_eq_mul (M : AbilityModel) (r : ℕ → ℝ) (y : ℝ) : rho M r y = y * sig M r y := by
  unfold rho sig
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem continuousOn_sigw (M : AbilityModel) (r : ℕ → ℝ) :
    ContinuousOn (fun y => sig M r y * (1 - M.F y ^ M.n)) (Icc (0 : ℝ) 1) := by
  unfold sig
  exact (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul
    (continuousOn_ordPDF M _ _)).mul (continuousOn_w M)

theorem sigw_linear (M : AbilityModel) (r : ℕ → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ y in s..1, sig M r y * (1 - M.F y ^ M.n) =
      ∑ j ∈ Finset.Icc 1 (M.n - 1), (r j - r (j + 1)) * aj M j s := by
  unfold sig aj
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  · intro j _
    apply intervalIntegrable_of_Icc _ hs ⟨zero_le_one, le_rfl⟩
    exact (continuousOn_const.mul (continuousOn_ordPDF M _ _)).mul (continuousOn_w M)

theorem aj_eq (M : AbilityModel) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n - 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    aj M j s = Ij M j s - Hj M j s * (1 - M.F s ^ M.n) := by
  unfold aj
  rw [byparts_aj M (M.n - 1) (M.n - j) (by omega) (by omega) hs]
  unfold Ij Hj
  rw [← integral_dFn M hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · congr 1; ext y; ring
  · exact intervalIntegrable_of_Icc ((continuousOn_Hj M j).mul (continuousOn_dFn M)) hs
      ⟨zero_le_one, le_rfl⟩
  · exact (intervalIntegrable_of_Icc (continuousOn_dFn M) hs ⟨zero_le_one, le_rfl⟩).const_mul _

theorem Ij_n (M : AbilityModel) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Ij M M.n s = 1 - M.F s ^ M.n := by
  unfold Ij
  simp only [Hj_n, one_mul]
  exact integral_dFn M hs

theorem aj_nonneg (M : AbilityModel) (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ aj M j s := by
  unfold aj
  apply intervalIntegral.integral_nonneg hs.2
  intro y hy
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hy.1, hy.2⟩
  exact mul_nonneg (ordPDF_nonneg M _ _ hyI) (w_mem M hyI).1

theorem aj_anti (M : AbilityModel) (j : ℕ) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hss : s ≤ s') : aj M j s' ≤ aj M j s := by
  unfold aj
  have hc : ContinuousOn (fun y => ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n))
      (Icc (0 : ℝ) 1) := (continuousOn_ordPDF M (M.n - 1) (M.n - j)).mul (continuousOn_w M)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Icc hc hs hs') (intervalIntegrable_of_Icc hc hs' ⟨zero_le_one, le_rfl⟩)
  have : 0 ≤ ∫ y in s..s', ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n) := by
    apply intervalIntegral.integral_nonneg hss
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hy.1, hy.2.trans hs'.2⟩
    exact mul_nonneg (ordPDF_nonneg M _ _ hyI) (w_mem M hyI).1
  linarith

theorem aj_one_pos (M : AbilityModel) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1) :
    0 < aj M 1 s := by
  unfold aj
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hs1
  · exact intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)) hs
      ⟨zero_le_one, le_rfl⟩
  · intro y hy
    have hy0 : 0 < y := hs.1.trans_lt hy.1
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy.2.le⟩
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy0
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hw : 0 < 1 - M.F y ^ M.n := by
      have : M.F y ^ M.n < 1 := pow_lt_one₀ hFy.le hFy1 (by have := M.hn; omega)
      linarith
    have hg : 0 < ordPDF (M.n - 1) (M.n - 1) M.F M.f y := by
      unfold ordPDF
      have hN : (0 : ℝ) < ((M.n - 1 : ℕ) : ℝ) := by
        have : 0 < M.n - 1 := by have := M.hn; omega
        exact_mod_cast this
      have := M.hpos y hyI
      have := Nat.choose_pos (le_refl (M.n - 1 - 1))
      have hc : (0 : ℝ) < ((M.n - 1 - 1).choose (M.n - 1 - 1) : ℝ) := by exact_mod_cast this
      have : 0 < 1 - M.F y := by linarith
      positivity
    exact mul_pos hg hw

theorem aj_le (M : AbilityModel) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n - 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : aj M j s ≤ j * aj M 1 s := by
  rcases eq_or_lt_of_le hj1 with h | h
  · subst h; simp
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1; simp [aj]
  · exact (aj_gap M j h hjn hs h1).le

theorem expReward_eq_Hj (M : AbilityModel) (r : ℕ → ℝ) (s : ℝ) :
    expReward M r s = ∑ j ∈ Finset.Icc 1 M.n, (r j - r (j + 1)) * Hj M j s := rfl

theorem expReward_mono (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hss : s ≤ s') :
    expReward M r s ≤ expReward M r s' := by
  rw [expReward_eq_Hj, expReward_eq_Hj]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_Icc] at hj
  have := feasible_antitone M.n budget r hr hj.1 (Nat.le_succ j) (by omega)
  exact mul_le_mul_of_nonneg_left (Hj_mono M j hs hs' hss) (by linarith)

/-- The winner-take-all entry threshold `a_W ∈ (0,1)` satisfies `B F(a_W)^{n-1} = c_p`. -/
theorem wta_threshold (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp) (hb : cp < budget) :
    0 < amin M (equalSplit budget 1) cp ∧ amin M (equalSplit budget 1) cp < 1 ∧
      budget * M.F (amin M (equalSplit budget 1) cp) ^ (M.n - 1) = cp := by
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  have hpos := amin_wta_pos M budget cp hcp hb
  have hlt := amin_wta_lt_one M budget cp hb
  set a := amin M (equalSplit budget 1) cp with ha
  have hR : ∀ y, expReward M (equalSplit budget 1) y = budget * M.F y ^ (M.n - 1) := by
    intro y
    rw [expReward_equalSplit M budget 1 le_rfl hn1, ordCDF_top]; simp
  have hatt := amin_attained M _ cp (continuousOn_expReward_eq M budget 1 le_rfl hn1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hR, M.hF1]; simp; linarith⟩
  rw [← ha, hR] at hatt
  refine ⟨hpos, hlt, le_antisymm ?_ hatt⟩
  by_contra hgt
  push_neg at hgt
  have hgt' : cp < expReward M (equalSplit budget 1) a := by rw [hR]; exact hgt
  obtain ⟨x, hxI, hxa, hx⟩ := exists_left_of_gt
    (continuousOn_expReward_eq M budget 1 le_rfl hn1) hpos hlt.le hgt'
  have := amin_le_of_mem M _ cp x hxI hx.le
  linarith

theorem sigw_wta (M : AbilityModel) (budget : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ y in s..1, sig M (equalSplit budget 1) y * (1 - M.F y ^ M.n) = budget * aj M 1 s := by
  rw [sigw_linear M _ hs, Finset.sum_eq_single 1]
  · simp [equalSplit]
  · intro j hj hj1
    rw [Finset.mem_Icc] at hj
    have : equalSplit budget 1 j - equalSplit budget 1 (j + 1) = 0 := by
      unfold equalSplit; rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := M.hn; omega⟩) h

/-- `V_B = B a_1(a_W)`. -/
theorem VB_eq (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp) (hb : cp < budget) :
    ∫ y in (0 : ℝ)..1, max (budget * M.F y ^ (M.n - 1) - cp) 0 * dFn M y =
      budget * aj M 1 (amin M (equalSplit budget 1) cp) := by
  obtain ⟨hpos, hlt, heq⟩ := wta_threshold M budget cp hcp hb
  set a := amin M (equalSplit budget 1) cp with ha
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, hlt.le⟩
  have hc : ContinuousOn (fun y => max (budget * M.F y ^ (M.n - 1) - cp) 0 * dFn M y)
      (Icc (0 : ℝ) 1) :=
    ContinuousOn.mul (ContinuousOn.sup (ContinuousOn.sub (continuousOn_const.mul
      ((continuousOn_F M).pow _)) continuousOn_const) continuousOn_const) (continuousOn_dFn M)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Icc hc ⟨le_rfl, zero_le_one⟩ haI)
    (intervalIntegrable_of_Icc hc haI ⟨zero_le_one, le_rfl⟩)]
  have h1 : ∫ y in (0 : ℝ)..a, max (budget * M.F y ^ (M.n - 1) - cp) 0 * dFn M y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le hpos.le] at hy
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hlt.le⟩
      have : budget * M.F y ^ (M.n - 1) ≤ cp := by
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact pow_le_pow_left₀ (F_nonneg M hyI) (F_mono M hyI haI hy.2) _
      simp only [max_eq_right (by linarith : budget * M.F y ^ (M.n - 1) - cp ≤ 0), zero_mul]
  have h2 : ∫ y in a..1, max (budget * M.F y ^ (M.n - 1) - cp) 0 * dFn M y =
      budget * aj M 1 a := by
    rw [aj_eq M 1 le_rfl (by have := M.hn; omega) haI]
    unfold Ij
    rw [intervalIntegral.integral_congr (g := fun y => budget * (Hj M 1 y * dFn M y) -
      cp * dFn M y)]
    · rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_dFn M haI, Hj_one, ← heq]
      · ring
      · exact (intervalIntegrable_of_Icc ((continuousOn_Hj M 1).mul (continuousOn_dFn M)) haI
          ⟨zero_le_one, le_rfl⟩).const_mul _
      · exact (intervalIntegrable_of_Icc (continuousOn_dFn M) haI
          ⟨zero_le_one, le_rfl⟩).const_mul _
    · intro y hy
      rw [uIcc_of_le hlt.le] at hy
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hpos.le.trans hy.1, hy.2⟩
      have : cp ≤ budget * M.F y ^ (M.n - 1) := by
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact pow_le_pow_left₀ (F_nonneg M haI) (F_mono M haI hyI hy.1) _
      simp only [max_eq_left (by linarith : 0 ≤ budget * M.F y ^ (M.n - 1) - cp), Hj_one]
      ring
  rw [h1, h2, zero_add]

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

theorem continuousOn_expReward2 (M : AbilityModel) (r : ℕ → ℝ) :
    ContinuousOn (expReward M r) (Icc (0 : ℝ) 1) := by
  unfold expReward
  apply continuousOn_finset_sum
  intro j _
  exact continuousOn_const.mul ((continuous_ordCDF _ _).comp_continuousOn (continuousOn_F M))

theorem continuousOn_lam (M : AbilityModel) (r : ℕ → ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => ∫ y in (max t α)..1, sig M r y * (1 - M.F y ^ M.n))
      (Icc (0 : ℝ) 1) := by
  have hPc : ContinuousOn (fun t => ∫ y in t..1, sig M r y * (1 - M.F y ^ M.n))
      (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun y => sig M r y * (1 - M.F y ^ M.n)) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]
          exact (continuousOn_sigw M r).integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  apply hPc.comp (continuous_id.max continuous_const).continuousOn
  intro t ht
  exact ⟨le_max_of_le_right hα.1, max_le ht.2 hα.2⟩

theorem bestExpected_layer (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ)
    (hr : Feasible M.n budget r) (cp : ℝ) :
    bestExpected M r cp = ∫ t in (0 : ℝ)..1,
      ∫ y in (max t (amin M r cp))..1, sig M r y * (1 - M.F y ^ M.n) := by
  have hα := amin_mem_Icc M r cp
  rw [bestExpected_eq M budget r hr cp, ← intervalIntegral.integral_of_le hα.2,
    ← layer_cake (continuousOn_sigw M r) hα]
  congr 1; ext y; rw [rho_eq_mul]; ring

/-- The pointwise layer comparison `Λ_r(t) ≤ Λ_W(t)`. -/
theorem lam_le (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp) (hb : cp < budget)
    (r : ℕ → ℝ) (hr : Feasible M.n budget r) (hα1 : amin M r cp < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ y in (max t (amin M r cp))..1, sig M r y * (1 - M.F y ^ M.n) ≤
      ∫ y in (max t (amin M (equalSplit budget 1) cp))..1,
        sig M (equalSplit budget 1) y * (1 - M.F y ^ M.n) := by
  have hn2 := M.hn
  have hB0 : 0 < budget := by linarith
  obtain ⟨hWpos, hWlt, hWeq⟩ := wta_threshold M budget cp hcp hb
  set α := amin M r cp with hαdef
  set αW := amin M (equalSplit budget 1) cp with hαW
  have hαI : α ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M r cp
  set s := max t α with hsdef
  set sW := max t αW with hsWdef
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_right hαI.1, max_le ht.2 hαI.2⟩
  have hsWI : sW ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_right hWpos.le, max_le ht.2 hWlt.le⟩
  rw [sigw_wta M budget hsWI, sigw_linear M r hsI]
  set δ : ℕ → ℝ := fun j => r j - r (j + 1) with hδdef
  have hδ0 : ∀ j ∈ Finset.Icc 1 M.n, 0 ≤ δ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have := feasible_antitone M.n budget r hr hj.1 (Nat.le_succ j) (by omega)
    simp only [hδdef]; linarith
  have hδ0' : ∀ j ∈ Finset.Icc 1 (M.n - 1), 0 ≤ δ j := fun j hj =>
    hδ0 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have habel : ∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * δ j ≤ budget := by
    have := abel_sum r M.n
    rw [hr.2.2.1 (M.n + 1) (by omega), mul_zero, sub_zero] at this
    simp only [hδdef]; rw [this]; exact hr.2.2.2.2
  have hδn : 0 ≤ δ M.n := hδ0 M.n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hpart : ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j ≤ budget := by
    rw [sum_split_top M.n (by omega)] at habel
    have : (0 : ℝ) ≤ M.n * δ M.n := mul_nonneg (Nat.cast_nonneg _) hδn
    linarith
  by_cases hcase : αW ≤ s
  · have hsWs : sW ≤ s := max_le (le_max_left t α) hcase
    calc ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j s
        ≤ ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 s) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (aj_le M j (Finset.mem_Icc.mp hj).1
            (Finset.mem_Icc.mp hj).2 hsI) (hδ0' j hj)
      _ = (∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) * aj M 1 s := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ budget * aj M 1 s := mul_le_mul_of_nonneg_right hpart (aj_nonneg M 1 hsI)
      _ ≤ budget * aj M 1 sW := mul_le_mul_of_nonneg_left (aj_anti M 1 hsWI hsI hsWs) hB0.le
  · push_neg at hcase
    have hsWeq : sW = αW := max_eq_right ((le_max_left t α).trans hcase.le)
    rw [hsWeq, ← VB_eq M budget cp hcp hb]
    set V := ∫ y in (0 : ℝ)..1, max (budget * M.F y ^ (M.n - 1) - cp) 0 * dFn M y with hV
    have hV0 : 0 ≤ V := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro y hy
      exact mul_nonneg (le_max_right _ _) (dFn_nonneg M hy)
    -- participation at `s`
    have hSne : ∃ a ∈ Icc (0 : ℝ) 1, cp ≤ expReward M r a := by
      by_contra hno
      push_neg at hno
      have := amin_eq_one_of_lt M r cp hno
      rw [← hαdef] at this; linarith
    have hRα := amin_attained M r cp (continuousOn_expReward2 M r) hSne
    have hRs : cp ≤ expReward M r s :=
      hRα.trans (expReward_mono M budget r hr hαI hsI (le_max_right t α))
    set E := 1 - M.F s ^ M.n with hE
    have hE0 : 0 ≤ E := (w_mem M hsI).1
    have hLHS : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j s =
        ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * Ij M j s -
          (∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * Hj M j s) * E := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [aj_eq M j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hsI]; ring
    have hR : expReward M r s = ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * Hj M j s + δ M.n := by
      rw [expReward_eq_Hj, sum_split_top M.n (by omega), Hj_n, mul_one]
    have hfull : ∑ j ∈ Finset.Icc 1 M.n, δ j * Ij M j s =
        ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * Ij M j s + δ M.n * E := by
      rw [sum_split_top M.n (by omega), Ij_n M hsI]
    have hcs : ∑ j ∈ Finset.Icc 1 M.n, δ j * Ij M j s ≤ V + cp * E := by
      calc ∑ j ∈ Finset.Icc 1 M.n, δ j * Ij M j s
          ≤ ∑ j ∈ Finset.Icc 1 M.n, ((j : ℝ) * δ j / budget) * (V + cp * E) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj := Finset.mem_Icc.mp hj
            have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
            have h := cstar M budget cp hB0 j hj.1 hj.2 hsI
            have hd := hδ0 j (Finset.mem_Icc.mpr hj)
            have e : δ j * Ij M j s = ((j : ℝ) * δ j / budget) * (budget / j * Ij M j s) := by
              field_simp
            rw [e]
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * δ j) / budget * (V + cp * E) := by
            rw [← Finset.sum_mul, Finset.sum_div]
        _ ≤ 1 * (V + cp * E) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one hB0]; exact habel
        _ = V + cp * E := one_mul _
    rw [hLHS]
    have : cp * E ≤ expReward M r s * E := mul_le_mul_of_nonneg_right hRs hE0
    nlinarith

theorem integral_pos_of_point {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1) (ht1 : t0 < 1)
    (hpos : 0 < g t0) : 0 < ∫ t in (0 : ℝ)..1, g t := by
  have hcw := hg t0 ht0
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨ε, hε, hball⟩ := hcw (g t0 / 2) (by linarith)
  set t1 := min (t0 + ε / 2) 1 with ht1def
  have ht01 : t0 < t1 := lt_min (by linarith) ht1
  have ht1I : t1 ∈ Icc (0 : ℝ) 1 := ⟨ht0.1.trans ht01.le, min_le_right _ _⟩
  have hI := fun {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) =>
    intervalIntegrable_of_Icc hg ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI ⟨le_rfl, zero_le_one⟩ ht0)
    (hI ht0 ⟨zero_le_one, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals (hI ht0 ht1I)
    (hI ht1I ⟨zero_le_one, le_rfl⟩)]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..t0, g t :=
    intervalIntegral.integral_nonneg ht0.1 fun t ht => hnn t ⟨ht.1, ht.2.trans ht0.2⟩
  have h3 : 0 ≤ ∫ t in t1..1, g t :=
    intervalIntegral.integral_nonneg ht1I.2 fun t ht => hnn t ⟨ht1I.1.trans ht.1, ht.2⟩
  have h2 : (t1 - t0) * (g t0 / 2) ≤ ∫ t in t0..t1, g t := by
    have := intervalIntegral.integral_mono_on ht01.le (intervalIntegrable_const (c := g t0 / 2))
      (hI ht0 ht1I) (by
        intro t ht
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.1.trans ht.1, ht.2.trans ht1I.2⟩
        have hd : dist t t0 < ε := by
          rw [Real.dist_eq, abs_lt]
          constructor
          · linarith [ht.1]
          · have : t1 ≤ t0 + ε / 2 := min_le_left _ _
            linarith [ht.2]
        have := hball htI hd
        rw [Real.dist_eq, abs_lt] at this
        linarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have : 0 < (t1 - t0) * (g t0 / 2) := mul_pos (by linarith) (by linarith)
  linarith

theorem first_term_wta_proof (M : AbilityModel) (budget cp : ℝ)
    (hcp : 0 < cp) (hbudget : cp < budget)
    (hupper : budget < (M.n : ℝ) * cp)
    (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    (hne : r ≠ equalSplit budget 1) :
    bestExpected M r cp < bestExpected M (equalSplit budget 1) cp := by
  have hn2 := M.hn
  have hn1 : 1 ≤ M.n := by omega
  have hB0 : 0 < budget := by linarith
  have hW : Feasible M.n budget (equalSplit budget 1) :=
    equalSplit_feasible M.n budget hB0.le 1 le_rfl hn1
  obtain ⟨hWpos, hWlt, hWeq⟩ := wta_threshold M budget cp hcp hbudget
  set αW := amin M (equalSplit budget 1) cp with hαW
  have hαWI : αW ∈ Icc (0 : ℝ) 1 := ⟨hWpos.le, hWlt.le⟩
  set α := amin M r cp with hαdef
  have hαI : α ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M r cp
  have hLW_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ y in (max t αW)..1,
      sig M (equalSplit budget 1) y * (1 - M.F y ^ M.n) := by
    intro t ht
    rw [sigw_wta M budget ⟨le_max_of_le_right hWpos.le, max_le ht.2 hWlt.le⟩]
    exact mul_nonneg hB0.le (aj_nonneg M 1 ⟨le_max_of_le_right hWpos.le, max_le ht.2 hWlt.le⟩)
  rw [bestExpected_layer M budget r hr cp, bestExpected_layer M budget _ hW cp]
  rcases eq_or_lt_of_le hαI.2 with hα1 | hα1
  · -- no entry under `r`
    have h0 : ∫ t in (0 : ℝ)..1, ∫ y in (max t α)..1, sig M r y * (1 - M.F y ^ M.n) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [hα1]
        beta_reduce
        rw [max_eq_right ht.2, intervalIntegral.integral_same]
    rw [← hαdef, h0]
    apply integral_pos_of_point (continuousOn_lam M _ hαWI) hLW_nn hαWI hWlt
    simp only [max_self]
    rw [sigw_wta M budget hαWI]
    exact mul_pos hB0 (aj_one_pos M hαWI hWlt)
  -- the main case
  set g : ℝ → ℝ := fun t => (∫ y in (max t αW)..1,
      sig M (equalSplit budget 1) y * (1 - M.F y ^ M.n)) -
    ∫ y in (max t α)..1, sig M r y * (1 - M.F y ^ M.n) with hg
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuousOn_lam M _ hαWI).sub (continuousOn_lam M r hαI)
  have hgnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    have := lam_le M budget cp hcp hbudget r hr hα1 ht
    simp only [hg]; linarith
  set t0 := max α αW with ht0
  have ht0I : t0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_right hWpos.le, max_le hαI.2 hWlt.le⟩
  have ht01 : t0 < 1 := max_lt hα1 hWlt
  have hgt0 : 0 < g t0 := by
    have e1 : max t0 α = t0 := max_eq_left (le_max_left _ _)
    have e2 : max t0 αW = t0 := max_eq_left (le_max_right _ _)
    simp only [hg, e1, e2]
    rw [sigw_wta M budget ht0I, sigw_linear M r ht0I]
    set δ : ℕ → ℝ := fun j => r j - r (j + 1) with hδdef
    have hδ0 : ∀ j ∈ Finset.Icc 1 M.n, 0 ≤ δ j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have := feasible_antitone M.n budget r hr hj.1 (Nat.le_succ j) (by omega)
      simp only [hδdef]; linarith
    set T := ∑ j ∈ Finset.Icc 1 M.n, r j with hT
    have habel : ∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * δ j = T := by
      have := abel_sum r M.n
      rw [hr.2.2.1 (M.n + 1) (by omega), mul_zero, sub_zero] at this
      simp only [hδdef]; rw [this]
    have hTB : T ≤ budget := hr.2.2.2.2
    have hsplit := sum_split_top M.n hn1 (fun j => (j : ℝ) * δ j)
    rw [habel] at hsplit
    have ha1 := aj_one_pos M ht0I ht01
    have hterm : ∀ j ∈ Finset.Icc 1 (M.n - 1), 0 ≤ δ j * ((j : ℝ) * aj M 1 t0 - aj M j t0) := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      apply mul_nonneg (hδ0 j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩))
      linarith [aj_le M j hj'.1 hj'.2 ht0I]
    have hdecomp : budget * aj M 1 t0 - ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j t0 =
        ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t0 - aj M j t0) +
          aj M 1 t0 * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) := by
      have : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t0 - aj M j t0) =
          aj M 1 t0 * ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j -
            ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j t0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this]; ring
    have hδn : 0 ≤ δ M.n := hδ0 M.n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
    have hS := Finset.sum_nonneg hterm
    by_contra hcon
    push_neg at hcon
    have hpartle : ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j ≤ budget := by
      have : (0 : ℝ) ≤ M.n * δ M.n := mul_nonneg (Nat.cast_nonneg _) hδn
      linarith
    have hS0 : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t0 - aj M j t0) = 0 := by
      have : 0 ≤ aj M 1 t0 * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) :=
        mul_nonneg ha1.le (by linarith)
      linarith
    have hP0 : aj M 1 t0 * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) = 0 := by
      have : 0 ≤ aj M 1 t0 * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) :=
        mul_nonneg ha1.le (by linarith)
      linarith
    have hpart_eq : ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j = budget := by
      rcases mul_eq_zero.mp hP0 with h | h
      · linarith
      · linarith
    have hδn0 : δ M.n = 0 := by
      have hn0 : (0 : ℝ) < M.n := by exact_mod_cast (show 0 < M.n by omega)
      have : (M.n : ℝ) * δ M.n ≤ 0 := by linarith
      nlinarith
    have hTeq : T = budget := by rw [hδn0, mul_zero, add_zero] at hsplit; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hS0
    apply hne
    apply eq_wta_of M.n hn2 budget r hr _ hTeq
    intro j hj2 hjn
    rcases eq_or_lt_of_le hjn with h | h
    · rw [h]; exact hδn0
    · have hj := hall j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hlt := aj_gap M j hj2 (by omega) ht0I ht01
      rcases mul_eq_zero.mp hj with h' | h'
      · exact h'
      · linarith
  have hpos := integral_pos_of_point hgc hgnn ht0I ht01 hgt0
  simp only [hg] at hpos
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_of_Icc (continuousOn_lam M _ hαWI) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)
    (intervalIntegrable_of_Icc (continuousOn_lam M r hαI) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)] at hpos
  linarith

end InnovContest.Rewards



open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

/-- Embedding of a finite reward vector as an allocation on ranks `1,…,n`. -/
noncomputable def emb (n : ℕ) (x : Fin n → ℝ) : ℕ → ℝ :=
  fun j => if h : 1 ≤ j ∧ j ≤ n then x ⟨j - 1, by omega⟩ else 0

theorem continuous_emb_apply (n j : ℕ) : Continuous (fun x : Fin n → ℝ => emb n x j) := by
  unfold emb
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem emb_of_feasible (n : ℕ) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible n budget r) :
    emb n (fun i => r (i.1 + 1)) = r := by
  funext j
  unfold emb
  split_ifs with h
  · show r (j - 1 + 1) = r j
    congr 1; omega
  · by_cases hj : j = 0
    · rw [hj, hr.1]
    · exact (hr.2.2.1 j (by omega)).symm

/-- The feasible set in coordinates. -/
def Kset (n : ℕ) (budget : ℝ) : Set (Fin n → ℝ) := {x | Feasible n budget (emb n x)}

theorem isClosed_Kset (n : ℕ) (budget : ℝ) : IsClosed (Kset n budget) := by
  have h : Kset n budget =
      {x | emb n x 0 = 0} ∩
      (⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ n), {x | emb n x (j + 1) ≤ emb n x j}) ∩
      (⋂ j : ℕ, ⋂ (_ : n < j), {x | emb n x j = 0}) ∩
      {x | 0 ≤ emb n x n} ∩
      {x | ∑ j ∈ Finset.Icc 1 n, emb n x j ≤ budget} := by
    ext x
    simp only [Kset, Feasible, mem_setOf_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [h]
  refine ((((isClosed_eq (continuous_emb_apply n 0) continuous_const).inter ?_).inter ?_).inter
    (isClosed_le continuous_const (continuous_emb_apply n n))).inter
    (isClosed_le (continuous_finset_sum _ (fun j _ => continuous_emb_apply n j)) continuous_const)
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_emb_apply n (j + 1)) (continuous_emb_apply n j)
  · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_emb_apply n j) continuous_const

theorem isCompact_Kset (n : ℕ) (budget : ℝ) : IsCompact (Kset n budget) := by
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := budget))).of_isClosed_subset
    (isClosed_Kset n budget)
  intro x hx
  simp only [Set.mem_pi, mem_univ, true_implies, mem_Icc]
  intro i
  have he : emb n x (i.1 + 1) = x i := by
    unfold emb; rw [dif_pos ⟨by omega, by omega⟩]
    congr 1
  rw [← he]
  have hx' : Feasible n budget (emb n x) := hx
  have h0 := feasible_nonneg n budget _ hx' (j := i.1 + 1) (by omega) (by omega)
  refine ⟨h0, ?_⟩
  have := Finset.single_le_sum (f := fun j => emb n x j) (fun j hj => feasible_nonneg n budget _ hx'
    (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ i.1 + 1), (by omega : i.1 + 1 ≤ n)⟩)
  exact this.trans hx'.2.2.2.2

/-- The objective as a function of the entry threshold. -/
noncomputable def Psi (M : AbilityModel) (r : ℕ → ℝ) (cf a : ℝ) : ℝ :=
  (∫ y in a..1, rho M r y * (1 - M.F y ^ M.n)) - cf * M.F a ^ M.n

theorem obj_eq_Psi (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    (cp cf : ℝ) : firmObjective M r cp cf = Psi M r cf (amin M r cp) := by
  unfold firmObjective Psi
  rw [bestExpected_eq M budget r hr cp, failProb_eq,
    ← intervalIntegral.integral_of_le (amin_mem_Icc M r cp).2]

theorem continuousOn_rw (M : AbilityModel) (r : ℕ → ℝ) :
    ContinuousOn (fun y => rho M r y * (1 - M.F y ^ M.n)) (Icc (0 : ℝ) 1) :=
  (continuousOn_rho M r).mul (continuousOn_w M)

theorem Psi_anti (M : AbilityModel) (budget : ℝ) (r : ℕ → ℝ) (hr : Feasible M.n budget r)
    {cf : ℝ} (hcf : 0 ≤ cf) {a a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (haa : a ≤ a') : Psi M r cf a' ≤ Psi M r cf a := by
  unfold Psi
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_Icc (continuousOn_rw M r) ha ha')
    (intervalIntegrable_of_Icc (continuousOn_rw M r) ha' ⟨zero_le_one, le_rfl⟩)
  have hnn : 0 ≤ ∫ y in a..a', rho M r y * (1 - M.F y ^ M.n) := by
    apply intervalIntegral.integral_nonneg haa
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hy.1, hy.2.trans ha'.2⟩
    exact mul_nonneg (rho_nonneg M budget r hr hyI) (w_mem M hyI).1
  have hF : M.F a ^ M.n ≤ M.F a' ^ M.n :=
    pow_le_pow_left₀ (F_nonneg M ha) (F_mono M ha ha' haa) _
  nlinarith [mul_le_mul_of_nonneg_left hF hcf]

theorem continuousOn_Psi (M : AbilityModel) (r : ℕ → ℝ) (cf : ℝ) :
    ContinuousOn (Psi M r cf) (Icc (0 : ℝ) 1) := by
  unfold Psi
  have h1 : ContinuousOn (fun a => ∫ y in a..1, rho M r y * (1 - M.F y ^ M.n)) (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun y => rho M r y * (1 - M.F y ^ M.n)) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]
          exact (continuousOn_rw M r).integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  exact h1.sub (continuousOn_const.mul ((continuousOn_F M).pow _))

/-- Linearity of the first term in the reward differentials. -/
theorem integral_rho_linear (M : AbilityModel) (r : ℕ → ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ y in a..1, rho M r y * (1 - M.F y ^ M.n) =
      ∑ j ∈ Finset.Icc 1 (M.n - 1), (r j - r (j + 1)) *
        ∫ y in a..1, y * ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n) := by
  unfold rho
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext y; ring
  · intro j _
    apply intervalIntegrable_of_Icc _ ha ⟨zero_le_one, le_rfl⟩
    exact (continuousOn_const.mul (continuousOn_id.mul (continuousOn_ordPDF M _ _))).mul
      (continuousOn_w M)

theorem continuousOn_expReward (M : AbilityModel) (r : ℕ → ℝ) :
    ContinuousOn (expReward M r) (Icc (0 : ℝ) 1) := by
  unfold expReward
  apply continuousOn_finset_sum
  intro j _
  exact continuousOn_const.mul ((continuous_ordCDF _ _).comp_continuousOn (continuousOn_F M))

theorem expReward_diff (M : AbilityModel) (r r' : ℕ → ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    |expReward M r' a - expReward M r a| ≤
      ∑ j ∈ Finset.Icc 1 M.n, |(r' j - r' (j + 1)) - (r j - r (j + 1))| := by
  unfold expReward
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  have h0 := ordCDF_nonneg (M.n - 1) (M.n - j) (F_mem_Icc M ha)
  have h1 := ordCDF_le_one (M.n - 1) (M.n - j) (F_mem_Icc M ha)
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem usc_objective (M : AbilityModel) (budget cp cf : ℝ) (hcp : 0 ≤ cp) (hcf : 0 ≤ cf) :
    UpperSemicontinuousOn (fun x => firmObjective M (emb M.n x) cp cf) (Kset M.n budget) := by
  intro x hx y hy
  simp only at hy
  show ∀ᶠ x' in 𝓝[Kset M.n budget] x, firmObjective M (emb M.n x') cp cf < y
  have hxF : Feasible M.n budget (emb M.n x) := hx
  set r := emb M.n x with hr
  set α := amin M r cp with hα
  have hαI : α ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M r cp
  rw [obj_eq_Psi M budget r hxF] at hy
  set ε := y - Psi M r cf α with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  -- Step 1: continuity of `Psi r` at `α`
  have hcw := continuousOn_Psi M r cf α hαI
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨η, hη, hball⟩ := hcw (ε / 2) (by linarith)
  set a0 := max 0 (α - η / 2) with ha0
  have ha0I : a0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hαI.2])⟩
  have ha0α : a0 ≤ α := max_le hαI.1 (by linarith)
  have hPsi0 : Psi M r cf a0 < Psi M r cf α + ε / 2 := by
    have hd : dist a0 α < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : α - η / 2 ≤ a0 := le_max_right _ _
        linarith
      · linarith
    have := hball ha0I hd
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- Step 2: the first term at `a0` is continuous in the allocation
  set Ij : ℕ → ℝ := fun j =>
    ∫ y in a0..1, y * ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n) with hIj
  have hlin : ∀ x' : Fin M.n → ℝ, Psi M (emb M.n x') cf a0 =
      (∑ j ∈ Finset.Icc 1 (M.n - 1), (emb M.n x' j - emb M.n x' (j + 1)) * Ij j) -
        cf * M.F a0 ^ M.n := by
    intro x'
    unfold Psi
    rw [integral_rho_linear M _ ha0I]
  have hcontPsi : Continuous (fun x' : Fin M.n → ℝ => Psi M (emb M.n x') cf a0) := by
    have : (fun x' : Fin M.n → ℝ => Psi M (emb M.n x') cf a0) = fun x' =>
        (∑ j ∈ Finset.Icc 1 (M.n - 1), (emb M.n x' j - emb M.n x' (j + 1)) * Ij j) -
          cf * M.F a0 ^ M.n := funext hlin
    rw [this]
    exact (continuous_finset_sum _ fun j _ =>
      ((continuous_emb_apply _ j).sub (continuous_emb_apply _ (j + 1))).mul continuous_const).sub
        continuous_const
  have hev1 : ∀ᶠ x' in 𝓝 x, Psi M (emb M.n x') cf a0 < y :=
    hcontPsi.continuousAt.eventually_lt continuousAt_const (by rw [← hr]; linarith)
  -- Step 3: lower semicontinuity of the entry threshold
  have hev2 : ∀ᶠ x' in 𝓝 x, a0 ≤ amin M (emb M.n x') cp := by
    by_cases ha00 : a0 = 0
    · exact Eventually.of_forall fun x' => ha00 ▸ (amin_mem_Icc M _ cp).1
    have ha0lt : a0 < α := by
      have : a0 = α - η / 2 := by
        rcases max_choice 0 (α - η / 2) with h | h
        · exact absurd (ha0.trans h) ha00
        · exact ha0.trans h
      rw [this]; linarith
    -- uniform gap below `cp` on `[0, a0]`
    obtain ⟨am, hamI, hammax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_max_left 0 (α - η / 2)))
      ((continuousOn_expReward M r).mono (Icc_subset_Icc le_rfl ha0I.2))
    have hamlt : expReward M r am < cp := by
      by_contra hge
      push_neg at hge
      have := amin_le_of_mem M r cp am ⟨hamI.1, hamI.2.trans ha0I.2⟩ hge
      linarith [hamI.2]
    set κ := cp - expReward M r am with hκ
    have hκpos : 0 < κ := by rw [hκ]; linarith
    have hcontD : Continuous (fun x' : Fin M.n → ℝ => ∑ j ∈ Finset.Icc 1 M.n,
        |(emb M.n x' j - emb M.n x' (j + 1)) - (r j - r (j + 1))|) :=
      continuous_finset_sum _ fun j _ =>
        (((continuous_emb_apply _ j).sub (continuous_emb_apply _ (j + 1))).sub
          continuous_const).abs
    have hD0 : (∑ j ∈ Finset.Icc 1 M.n,
        |(emb M.n x j - emb M.n x (j + 1)) - (r j - r (j + 1))|) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [← hr]; simp
    have hev : ∀ᶠ x' in 𝓝 x, (∑ j ∈ Finset.Icc 1 M.n,
        |(emb M.n x' j - emb M.n x' (j + 1)) - (r j - r (j + 1))|) < κ :=
      hcontD.continuousAt.eventually_lt continuousAt_const (by rw [hD0]; exact hκpos)
    filter_upwards [hev] with x' hx'
    apply le_amin_of_forall M _ cp a0 ha0I.2
    intro a haI hca
    by_contra hlt
    push_neg at hlt
    have hd := expReward_diff M r (emb M.n x') haI
    have hmax : expReward M r a ≤ expReward M r am := hammax ⟨haI.1, hlt.le⟩
    have := (abs_lt.mp (lt_of_le_of_lt hd hx')).2
    linarith
  -- Step 4: combine
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev1, hev2] with x' h1 h2 hx'K
  have hx'F : Feasible M.n budget (emb M.n x') := hx'K
  rw [obj_eq_Psi M budget _ hx'F]
  exact lt_of_le_of_lt (Psi_anti M budget _ hx'F hcf ha0I (amin_mem_Icc M _ cp) h2) h1

theorem existence_proof (M : AbilityModel) (budget cp cf : ℝ)
    (hbudget : 0 < budget) (hcp : 0 ≤ cp) (hcf : 0 ≤ cf) :
    ∃ r : ℕ → ℝ, IsOptimal M budget cp cf r := by
  have hne : (Kset M.n budget).Nonempty := by
    refine ⟨0, ?_⟩
    have : emb M.n 0 = fun _ => 0 := by
      funext j; unfold emb; split_ifs <;> rfl
    show Feasible M.n budget (emb M.n 0)
    rw [this]
    refine ⟨rfl, fun _ _ _ => le_rfl, fun _ _ => rfl, le_rfl, ?_⟩
    simp only [Finset.sum_const_zero]; exact hbudget.le
  obtain ⟨x, hxK, hmax⟩ := (usc_objective M budget cp cf hcp hcf).exists_isMaxOn hne
    (isCompact_Kset M.n budget)
  refine ⟨emb M.n x, hxK, fun s hs => ?_⟩
  have hsK : (fun i : Fin M.n => s (i.1 + 1)) ∈ Kset M.n budget := by
    show Feasible M.n budget (emb M.n _)
    rw [emb_of_feasible M.n budget s hs]; exact hs
  have := hmax hsK
  simp only [mem_setOf_eq] at this
  rwa [emb_of_feasible M.n budget s hs] at this

end InnovContest.Rewards



open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

theorem bern_cross (N i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ N) {q q' : ℝ} (hq : 0 ≤ q)
    (hqq : q ≤ q') (hq' : q' ≤ 1) :
    q' ^ i * (1 - q') ^ (N - i) * (q ^ i' * (1 - q) ^ (N - i')) ≤
      q ^ i * (1 - q) ^ (N - i) * (q' ^ i' * (1 - q') ^ (N - i')) := by
  obtain ⟨d, rfl⟩ : ∃ d, i' = i + d := ⟨i' - i, by omega⟩
  have e1 : N - i = (N - (i + d)) + d := by omega
  rw [e1, pow_add, pow_add, pow_add, pow_add]
  have h0 : 0 ≤ q * (1 - q') := mul_nonneg hq (by linarith)
  have key : (q * (1 - q')) ^ d ≤ (q' * (1 - q)) ^ d := pow_le_pow_left₀ h0 (by nlinarith) _
  have hX : 0 ≤ (q * q') ^ i * ((1 - q) * (1 - q')) ^ (N - (i + d)) :=
    mul_nonneg (pow_nonneg (mul_nonneg hq (hq.trans hqq)) _)
      (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
  calc q' ^ i * ((1 - q') ^ (N - (i + d)) * (1 - q') ^ d) *
        (q ^ i * q ^ d * (1 - q) ^ (N - (i + d)))
      = ((q * q') ^ i * ((1 - q) * (1 - q')) ^ (N - (i + d))) * (q * (1 - q')) ^ d := by
        rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ ((q * q') ^ i * ((1 - q) * (1 - q')) ^ (N - (i + d))) * (q' * (1 - q)) ^ d :=
        mul_le_mul_of_nonneg_left key hX
    _ = q ^ i * ((1 - q) ^ (N - (i + d)) * (1 - q) ^ d) *
        (q' ^ i * q' ^ d * (1 - q') ^ (N - (i + d))) := by
        rw [mul_pow, mul_pow, mul_pow]; ring

/-- Binomial tails have monotone ratios: `ordCDF N K1 / ordCDF N K2` is nonincreasing for
`K1 ≤ K2`. -/
theorem ordCDF_ratio (N K1 K2 : ℕ) (hK : K1 ≤ K2) (hK2 : K2 ≤ N) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ 1) :
    ordCDF N K1 q' * ordCDF N K2 q ≤ ordCDF N K1 q * ordCDF N K2 q' := by
  set b : ℕ → ℝ → ℝ := fun i x => (N.choose i : ℝ) * x ^ i * (1 - x) ^ (N - i) with hb
  set A : ℝ → ℝ := fun x => ∑ i ∈ Finset.Ico K1 K2, b i x with hA
  have hsplit : ∀ x, ordCDF N K1 x = A x + ordCDF N K2 x := by
    intro x
    unfold ordCDF
    rw [hA]
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
  have hkey : A q' * ordCDF N K2 q ≤ A q * ordCDF N K2 q' := by
    simp only [hA, ordCDF]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro i' hi'
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_Icc] at hi'
    have := bern_cross N i i' (by omega) hi'.2 hq hqq hq'
    simp only [hb]
    have hc : (0 : ℝ) ≤ (N.choose i : ℝ) * (N.choose i' : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  rw [hsplit q', hsplit q]
  nlinarith

/-- `I(a,b) = ∫₀¹ F^a (1-F)^b f`. -/
noncomputable def Iab (M : AbilityModel) (a b : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, M.F y ^ a * (1 - M.F y) ^ b * M.f y

theorem continuousOn_Iab_integrand (M : AbilityModel) (a b : ℕ) :
    ContinuousOn (fun y => M.F y ^ a * (1 - M.F y) ^ b * M.f y) (Icc (0 : ℝ) 1) :=
  (((continuousOn_F M).pow _).mul ((continuousOn_const.sub (continuousOn_F M)).pow _)).mul M.hf

theorem Iab_parts (M : AbilityModel) (a b : ℕ) :
    ((a : ℝ) + 1) * Iab M a (b + 1) = ((b : ℝ) + 1) * Iab M (a + 1) b := by
  have hcont : ContinuousOn (fun y => M.F y ^ (a + 1) * (1 - M.F y) ^ (b + 1)) (Icc (0 : ℝ) 1) :=
    ((continuousOn_F M).pow _).mul ((continuousOn_const.sub (continuousOn_F M)).pow _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (f' := fun y => ((a : ℝ) + 1) * (M.F y ^ a * (1 - M.F y) ^ (b + 1) * M.f y) -
      ((b : ℝ) + 1) * (M.F y ^ (a + 1) * (1 - M.F y) ^ b * M.f y))
    (by
      intro y hy
      have hd := hasDerivAt_F M hy
      have := (hd.pow (a + 1)).mul ((hd.const_sub 1).pow (b + 1))
      refine this.congr_deriv ?_
      push_cast
      simp only [Nat.add_sub_cancel, Pi.pow_apply]
      ring)
    (by
      apply iI01
      exact (continuousOn_const.mul (continuousOn_Iab_integrand M a (b + 1))).sub
        (continuousOn_const.mul (continuousOn_Iab_integrand M (a + 1) b)))
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  · beta_reduce at h
    simp only [M.hF1, F_zero M, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero,
      sub_zero, zero_mul] at h
    unfold Iab
    linarith
  · exact (iI01 (continuousOn_Iab_integrand M a (b + 1))).const_mul _
  · exact (iI01 (continuousOn_Iab_integrand M (a + 1) b)).const_mul _

/-- `D_i = ∫₀¹ b_i(F) dF^n`. -/
noncomputable def Dval (M : AbilityModel) (i : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ((M.n - 1).choose i : ℝ) * M.F y ^ i * (1 - M.F y) ^ (M.n - 1 - i) * dFn M y

theorem Dval_eq (M : AbilityModel) (i : ℕ) :
    Dval M i = M.n * ((M.n - 1).choose i : ℝ) * Iab M (i + (M.n - 1)) (M.n - 1 - i) := by
  unfold Dval Iab dFn
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; rw [pow_add]; ring

theorem Dval_step (M : AbilityModel) (i : ℕ) (hi : i < M.n - 1) :
    Dval M (i + 1) * ((i : ℝ) + 1) = Dval M i * ((i : ℝ) + M.n) := by
  have hn2 := M.hn
  rw [Dval_eq, Dval_eq]
  have hp := Iab_parts M (i + (M.n - 1)) (M.n - 1 - i - 1)
  have e1 : M.n - 1 - i - 1 + 1 = M.n - 1 - i := by omega
  have e2 : i + (M.n - 1) + 1 = i + 1 + (M.n - 1) := by omega
  have e3 : M.n - 1 - (i + 1) = M.n - 1 - i - 1 := by omega
  rw [e1, e2] at hp
  rw [e3]
  have hc := Nat.choose_succ_right_eq (M.n - 1) i
  have hc' : ((M.n - 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      ((M.n - 1).choose i : ℝ) * ((M.n - 1 - i : ℕ) : ℝ) := by exact_mod_cast hc
  have ecast : ((M.n - 1 - i - 1 : ℕ) : ℝ) + 1 = ((M.n - 1 - i : ℕ) : ℝ) := by
    rw [show M.n - 1 - i = (M.n - 1 - i - 1) + 1 by omega]; push_cast; ring
  have ecast2 : ((i + (M.n - 1) : ℕ) : ℝ) + 1 = (i : ℝ) + M.n := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [ecast, ecast2] at hp
  calc (M.n : ℝ) * ((M.n - 1).choose (i + 1) : ℝ) * Iab M (i + 1 + (M.n - 1)) (M.n - 1 - i - 1) *
        ((i : ℝ) + 1)
      = (M.n : ℝ) * (((M.n - 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1)) *
          Iab M (i + 1 + (M.n - 1)) (M.n - 1 - i - 1) := by ring
    _ = (M.n : ℝ) * ((M.n - 1).choose i : ℝ) *
          (((M.n - 1 - i : ℕ) : ℝ) * Iab M (i + 1 + (M.n - 1)) (M.n - 1 - i - 1)) := by
          rw [hc']; ring
    _ = (M.n : ℝ) * ((M.n - 1).choose i : ℝ) *
          (((i : ℝ) + M.n) * Iab M (i + (M.n - 1)) (M.n - 1 - i)) := by rw [← hp]
    _ = _ := by ring

theorem Dval_pos (M : AbilityModel) (i : ℕ) (hi : i ≤ M.n - 1) : 0 < Dval M i := by
  unfold Dval
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ zero_lt_one
  · exact iI01 ((((continuousOn_const.mul ((continuousOn_F M).pow _)).mul
      ((continuousOn_const.sub (continuousOn_F M)).pow _))).mul (continuousOn_dFn M))
  · intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy.1
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hc : (0 : ℝ) < ((M.n - 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    have hd : 0 < dFn M y := by
      unfold dFn
      have := M.hpos y hyI
      have : (0 : ℝ) < M.n := by exact_mod_cast (show 0 < M.n by have := M.hn; omega)
      positivity
    have : 0 < 1 - M.F y := by linarith
    positivity

theorem Dval_strictMono (M : AbilityModel) {i i' : ℕ} (hii : i < i') (hi' : i' ≤ M.n - 1) :
    Dval M i < Dval M i' := by
  induction i', hii using Nat.le_induction with
  | base =>
    have h := Dval_step M i (by omega)
    have hp := Dval_pos M i (by omega)
    have hn : (2 : ℝ) ≤ M.n := by exact_mod_cast M.hn
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : Dval M i * ((i : ℝ) + 1) < Dval M (i + 1) * ((i : ℝ) + 1) := by
      rw [h]; nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h := Dval_step M k (by omega)
    have hp := Dval_pos M k (by omega)
    have hn : (2 : ℝ) ≤ M.n := by exact_mod_cast M.hn
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : Dval M k * ((k : ℝ) + 1) < Dval M (k + 1) * ((k : ℝ) + 1) := by
      rw [h]; nlinarith
    exact h1.trans (lt_of_mul_lt_mul_right this (by positivity))

/-- `u_j = ∫ H_j dF^n = ∑_{i ≥ n-j} D_i`. -/
theorem Ij_zero_eq (M : AbilityModel) (j : ℕ) :
    Ij M j 0 = ∑ i ∈ Finset.Icc (M.n - j) (M.n - 1), Dval M i := by
  unfold Ij Hj ordCDF Dval
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  intro i _
  exact iI01 ((((continuousOn_const.mul ((continuousOn_F M).pow _)).mul
    ((continuousOn_const.sub (continuousOn_F M)).pow _))).mul (continuousOn_dFn M))

theorem aj_zero_eq (M : AbilityModel) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n - 1) :
    aj M j 0 = Ij M j 0 := by
  rw [aj_eq M j hj1 hjn ⟨le_rfl, zero_le_one⟩]
  have : Hj M j 0 = 0 := by
    unfold Hj; rw [F_zero M]; exact ordCDF_at_zero _ _ (by omega)
  rw [this]; ring

/-- `u_j / j` is strictly decreasing. -/
theorem u_ratio (M : AbilityModel) {p m : ℕ} (hp1 : 1 ≤ p) (hpm : p < m) (hm : m ≤ M.n - 1) :
    (p : ℝ) * Ij M m 0 < m * Ij M p 0 := by
  have hn2 := M.hn
  -- one-step inequality
  have step : ∀ j, 1 ≤ j → j + 1 ≤ M.n - 1 →
      (j : ℝ) * Ij M (j + 1) 0 < (j + 1) * Ij M j 0 := by
    intro j hj1 hj2
    rw [Ij_zero_eq, Ij_zero_eq]
    have hins : Finset.Icc (M.n - (j + 1)) (M.n - 1) =
        insert (M.n - (j + 1)) (Finset.Icc (M.n - j) (M.n - 1)) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp; omega)]
    have hbig : (j : ℝ) * Dval M (M.n - (j + 1)) < ∑ i ∈ Finset.Icc (M.n - j) (M.n - 1), Dval M i := by
      have hcard : (Finset.Icc (M.n - j) (M.n - 1)).card = j := by
        rw [Nat.card_Icc]; omega
      have : ∑ i ∈ Finset.Icc (M.n - j) (M.n - 1), Dval M (M.n - (j + 1)) <
          ∑ i ∈ Finset.Icc (M.n - j) (M.n - 1), Dval M i := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨M.n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact Dval_strictMono M (by omega) hi.2
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at this
      exact this
    nlinarith
  have hv : ∀ j, 1 ≤ j → j + 1 ≤ M.n - 1 →
      Ij M (j + 1) 0 / ((j + 1 : ℕ) : ℝ) < Ij M j 0 / (j : ℝ) := by
    intro j h1 h2
    have := step j h1 h2
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [div_lt_div_iff₀ (by positivity) hj0]
    push_cast; linarith
  have hchain : ∀ d, p + d + 1 ≤ M.n - 1 →
      Ij M (p + d + 1) 0 / ((p + d + 1 : ℕ) : ℝ) < Ij M p 0 / (p : ℝ) := by
    intro d
    induction d with
    | zero => intro h; simpa using hv p hp1 (by omega)
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hv (p + d + 1) (by omega) (by omega)
      have e : p + (d + 1) + 1 = p + d + 1 + 1 := by omega
      rw [e]
      exact h2.trans h1
  obtain ⟨d, rfl⟩ : ∃ d, m = p + d + 1 := ⟨m - p - 1, by omega⟩
  have := hchain d hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [div_lt_div_iff₀ (by positivity) hp0] at this
  linarith

end InnovContest.Rewards

namespace InnovContest.Rewards

theorem aj_pair_gap (M : AbilityModel) {p m : ℕ} (hp1 : 1 ≤ p) (hpm : p < m) (hm : m ≤ M.n - 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1) :
    (p : ℝ) * aj M m s < m * aj M p s := by
  have hn2 := M.hn
  set N := M.n - 1 with hN
  set kp := M.n - p with hkp
  set km := M.n - m with hkm
  set d := m - p with hd
  have hd1 : 1 ≤ d := by omega
  set Cp : ℝ := ((N - 1).choose (kp - 1) : ℝ) with hCp
  set Cm : ℝ := ((N - 1).choose (km - 1) : ℝ) with hCm
  have hCp1 : 1 ≤ Cp := by
    have := Nat.choose_pos (show kp - 1 ≤ N - 1 by omega); rw [hCp]; exact_mod_cast this
  have hCm1 : 1 ≤ Cm := by
    have := Nat.choose_pos (show km - 1 ≤ N - 1 by omega); rw [hCm]; exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set gp : ℝ → ℝ := fun y => ordPDF N kp M.F M.f y with hgp
  set gm : ℝ → ℝ := fun y => ordPDF N km M.F M.f y with hgm
  set w : ℝ → ℝ := fun y => 1 - M.F y ^ M.n with hw
  set φ : ℝ → ℝ := fun y => w y * ((m : ℝ) * gp y - (p : ℝ) * gm y) with hφ
  have hφc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuousOn_w M).mul ((continuousOn_const.mul (continuousOn_ordPDF M _ _)).sub
      (continuousOn_const.mul (continuousOn_ordPDF M _ _)))
  set κ : ℝ → ℝ := fun q => (m : ℝ) * Cp * q ^ d - (p : ℝ) * Cm * (1 - q) ^ d with hκ
  have hfac : ∀ y, φ y =
      w y * (M.f y * (N * M.F y ^ (km - 1) * (1 - M.F y) ^ (p - 1))) * κ (M.F y) := by
    intro y
    have e1 : M.F y ^ (kp - 1) = M.F y ^ (km - 1) * M.F y ^ d := by
      rw [← pow_add]; congr 1; omega
    have e2 : N - kp = p - 1 := by omega
    have e3 : (1 - M.F y) ^ (N - km) = (1 - M.F y) ^ (p - 1) * (1 - M.F y) ^ d := by
      rw [← pow_add]; congr 1; omega
    simp only [hφ, hgp, hgm, hκ, ordPDF]
    rw [e1, e2, e3, hCp, hCm]
    ring
  have hκmono : ∀ q q' : ℝ, 0 ≤ q → q ≤ q' → q' ≤ 1 → κ q ≤ κ q' := by
    intro q q' hq hqq hq'
    have h1 : q ^ d ≤ q' ^ d := pow_le_pow_left₀ hq hqq _
    have h2 : (1 - q') ^ d ≤ (1 - q) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) _
    simp only [hκ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ m * Cp),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ p * Cm)]
  have hκc : ContinuousOn (fun y => κ (M.F y)) (Icc (0 : ℝ) 1) := by
    simp only [hκ]
    have hF := continuousOn_F M
    exact (continuousOn_const.mul (hF.pow _)).sub
      (continuousOn_const.mul ((continuousOn_const.sub hF).pow _))
  have hκ0 : κ (M.F 0) = -((p : ℝ) * Cm) := by
    simp only [hκ, F_zero M]
    rw [zero_pow (by omega)]; simp
  have hκ1 : κ (M.F 1) = (m : ℝ) * Cp := by
    simp only [hκ, M.hF1]
    rw [sub_self, zero_pow (by omega)]; simp
  obtain ⟨y0, hy0I, hy0⟩ : ∃ y0 ∈ Icc (0 : ℝ) 1, κ (M.F y0) = 0 := by
    have := intermediate_value_Icc (zero_le_one' ℝ) hκc
    have hmem : (0 : ℝ) ∈ Icc (κ (M.F 0)) (κ (M.F 1)) := by
      rw [hκ0, hκ1]; constructor <;> [nlinarith; positivity]
    exact this hmem
  have hpre : ∀ y ∈ Icc (0 : ℝ) 1,
      0 ≤ w y * (M.f y * (N * M.F y ^ (km - 1) * (1 - M.F y) ^ (p - 1))) := by
    intro y hy
    have := (w_mem M hy).1
    have := (M.hpos y hy).le
    have := pow_nonneg (F_nonneg M hy) (km - 1)
    have : 0 ≤ 1 - M.F y := by linarith [F_le_one M hy]
    have : 0 ≤ (1 - M.F y) ^ (p - 1) := pow_nonneg this _
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  have hneg : ∀ y ∈ Icc (0 : ℝ) 1, y ≤ y0 → φ y ≤ 0 := by
    intro y hy hyy
    rw [hfac]
    have : κ (M.F y) ≤ 0 := by
      rw [← hy0]
      exact hκmono _ _ (F_nonneg M hy) (F_mono M hy hy0I hyy) (F_le_one M hy0I)
    exact mul_nonpos_of_nonneg_of_nonpos (hpre y hy) this
  have hκstrict : ∀ y ∈ Icc (0 : ℝ) 1, y0 < y → 0 < κ (M.F y) := by
    intro y hy hyy
    have hFlt := F_strictMono M hy0I hy hyy
    have hq0 := F_nonneg M hy0I
    have hq1 := F_le_one M hy
    have h1 : M.F y0 ^ d < M.F y ^ d := pow_lt_pow_left₀ hFlt hq0 (by omega)
    have h2 : (1 - M.F y) ^ d ≤ (1 - M.F y0) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have : κ (M.F y0) < κ (M.F y) := by
      simp only [hκ]
      nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < m * Cp),
        mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ p * Cm)]
    linarith
  have hφpos : ∀ y ∈ Ioo (0 : ℝ) 1, y0 < y → 0 < φ y := by
    intro y hy hyy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    rw [hfac]
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy.1
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hwy : 0 < w y := by
      simp only [hw]
      have : M.F y ^ M.n < 1 := pow_lt_one₀ hFy.le hFy1 (by omega)
      linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have := M.hpos y hyI
    have := hκstrict y hyI hyy
    have : 0 < M.F y ^ (km - 1) := pow_pos hFy _
    have : 0 < (1 - M.F y) ^ (p - 1) := pow_pos (by linarith) _
    positivity
  -- `∫₀¹ φ = m u_p - p u_m > 0`
  have hint0 : ∫ y in (0 : ℝ)..1, φ y = m * aj M p 0 - p * aj M m 0 := by
    unfold aj
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; ext y; simp only [hφ, hgp, hgm, hw]
      rw [show M.n - 1 = N from rfl, show M.n - p = kp from rfl, show M.n - m = km from rfl]
      ring
    · exact (iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))).const_mul _
    · exact (iI01 ((continuousOn_ordPDF M _ _).mul (continuousOn_w M))).const_mul _
  have hphipos : 0 < ∫ y in (0 : ℝ)..1, φ y := by
    rw [hint0, aj_zero_eq M p hp1 (by omega), aj_zero_eq M m (by omega) hm]
    linarith [u_ratio M hp1 hpm hm]
  have hlin : ∫ y in s..1, φ y = m * aj M p s - p * aj M m s := by
    unfold aj
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; ext y; simp only [hφ, hgp, hgm, hw]
      rw [show M.n - 1 = N from rfl, show M.n - p = kp from rfl, show M.n - m = km from rfl]
      ring
    · exact (intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul
        (continuousOn_w M)) hs ⟨zero_le_one, le_rfl⟩).const_mul _
    · exact (intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul
        (continuousOn_w M)) hs ⟨zero_le_one, le_rfl⟩).const_mul _
  have hpos_tail : 0 < ∫ y in s..1, φ y := by
    by_cases hsy : s ≤ y0
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_Icc hφc ⟨le_rfl, zero_le_one⟩ hs)
        (intervalIntegrable_of_Icc hφc hs ⟨zero_le_one, le_rfl⟩)
      have hle : ∫ y in (0 : ℝ)..s, φ y ≤ 0 := by
        have := intervalIntegral.integral_mono_on hs.1
          (intervalIntegrable_of_Icc hφc ⟨le_rfl, zero_le_one⟩ hs)
          (intervalIntegrable_const (c := (0 : ℝ)))
          (fun y hy => hneg y ⟨hy.1, hy.2.trans hs.2⟩ (hy.2.trans hsy))
        simpa using this
      linarith
    · push_neg at hsy
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_of_Icc hφc hs ⟨zero_le_one, le_rfl⟩) _ hs1
      intro y hy
      exact hφpos y ⟨hs.1.trans_lt hy.1, hy.2⟩ (hsy.trans hy.1)
  linarith

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

/-- `C_j(α) = ∫_α^1 y g_j (1 - F^n)`. -/
noncomputable def Cval (M : AbilityModel) (j : ℕ) (a : ℝ) : ℝ :=
  ∫ y in a..1, y * ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n)

theorem continuousOn_maxlam {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => ∫ y in (max t α)..1, φ y) (Icc (0 : ℝ) 1) := by
  have hPc : ContinuousOn (fun t => ∫ y in t..1, φ y) (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := φ) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hφ.integrableOn_compact isCompact_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  apply hPc.comp (continuous_id.max continuous_const).continuousOn
  intro t ht
  exact ⟨le_max_of_le_right hα.1, max_le ht.2 hα.2⟩

theorem Cval_layer (M : AbilityModel) (j : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    Cval M j α = ∫ t in (0 : ℝ)..1, aj M j (max t α) := by
  unfold Cval aj
  rw [← layer_cake (φ := fun y => ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n))
    ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)) hα]
  congr 1; ext y; ring

theorem aj_pos (M : AbilityModel) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n - 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs1 : s < 1) : 0 < aj M j s := by
  unfold aj
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hs1
  · exact intervalIntegrable_of_Icc ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)) hs
      ⟨zero_le_one, le_rfl⟩
  · intro y hy
    have hy0 : 0 < y := hs.1.trans_lt hy.1
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy.2.le⟩
    have hFy : 0 < M.F y := by
      have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hyI hy0
      rwa [F_zero M] at this
    have hFy1 : M.F y < 1 := by
      have := F_strictMono M hyI ⟨zero_le_one, le_rfl⟩ hy.2
      rwa [M.hF1] at this
    have hw : 0 < 1 - M.F y ^ M.n := by
      have : M.F y ^ M.n < 1 := pow_lt_one₀ hFy.le hFy1 (by have := M.hn; omega)
      linarith
    have hg : 0 < ordPDF (M.n - 1) (M.n - j) M.F M.f y := by
      unfold ordPDF
      have hN : (0 : ℝ) < ((M.n - 1 : ℕ) : ℝ) := by
        have : 0 < M.n - 1 := by have := M.hn; omega
        exact_mod_cast this
      have := M.hpos y hyI
      have hc : (0 : ℝ) < ((M.n - 1 - 1).choose (M.n - j - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have : 0 < 1 - M.F y := by linarith
      positivity
    exact mul_pos hg hw

theorem Cval_pos (M : AbilityModel) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ M.n - 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hα1 : α < 1) : 0 < Cval M j α := by
  rw [Cval_layer M j hα]
  apply integral_pos_of_point (continuousOn_maxlam ((continuousOn_ordPDF M _ _).mul
    (continuousOn_w M)) hα) _ ⟨le_rfl, zero_le_one⟩ zero_lt_one
  · simp only [max_eq_right hα.1]
    exact aj_pos M j hj1 hjn hα hα1
  · intro t ht
    exact aj_nonneg M j ⟨le_max_of_le_right hα.1, max_le ht.2 hα.2⟩

theorem Cval_pair (M : AbilityModel) {p m : ℕ} (hp1 : 1 ≤ p) (hpm : p < m) (hm : m ≤ M.n - 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hα1 : α < 1) :
    (p : ℝ) * Cval M m α < m * Cval M p α := by
  rw [Cval_layer M m hα, Cval_layer M p hα]
  have hc := fun j => continuousOn_maxlam (φ := fun y => ordPDF (M.n - 1) (M.n - j) M.F M.f y *
    (1 - M.F y ^ M.n)) ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)) hα
  have hpos := integral_pos_of_point (g := fun t => (m : ℝ) * aj M p (max t α) -
      p * aj M m (max t α))
    ((continuousOn_const.mul (hc p)).sub (continuousOn_const.mul (hc m)))
    (by
      intro t ht
      have hsI : max t α ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_right hα.1, max_le ht.2 hα.2⟩
      rcases eq_or_lt_of_le hsI.2 with h | h
      · rw [h]; simp [aj]
      · have := aj_pair_gap M hp1 hpm hm hsI h; linarith)
    ⟨le_rfl, zero_le_one⟩ zero_lt_one
    (by
      simp only [max_eq_right hα.1]
      have := aj_pair_gap M hp1 hpm hm hα hα1; linarith)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hpos
  · linarith
  · exact (iI01 (hc p)).const_mul _
  · exact (iI01 (hc m)).const_mul _

/-- At the participation-maximal equal split, no equal split does better at its threshold. -/
theorem mstarP_extremal (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp)
    (hbudget : cp < budget) (hupper : budget < (M.n : ℝ) * cp) :
    let p := mstarP M budget cp
    let αp := amin M (equalSplit budget p) cp
    1 ≤ p ∧ p < M.n ∧ 0 < αp ∧ αp < 1 ∧ cp ≤ budget / p * Hj M p αp ∧
      ∀ m ∈ Finset.Icc 1 M.n, budget / m * Hj M m αp ≤ cp := by
  intro p αp
  have hn1 : 1 ≤ M.n := le_trans (by norm_num) M.hn
  obtain ⟨hpI, hpmin⟩ := mstarP_spec M budget cp
  have hp := Finset.mem_Icc.mp hpI
  have hpn : p < M.n := by
    rcases lt_or_eq_of_le hp.2 with h | h
    · exact h
    · exfalso
      have h1 := hpmin 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
      have : amin M (equalSplit budget p) cp = 1 := by
        show amin M (equalSplit budget (mstarP M budget cp)) cp = 1
        rw [show mstarP M budget cp = M.n from h]; exact amin_all_eq_one M budget cp hupper
      rw [this] at h1
      linarith [amin_wta_lt_one M budget cp hbudget]
  have hαlt : αp < 1 :=
    lt_of_le_of_lt (hpmin 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)) (amin_wta_lt_one M budget cp hbudget)
  have hR : ∀ m, 1 ≤ m → m ≤ M.n → ∀ y, expReward M (equalSplit budget m) y =
      budget / m * Hj M m y := fun m h1 h2 y => expReward_equalSplit M budget m h1 h2 y
  have hSne : ∃ a ∈ Icc (0 : ℝ) 1, cp ≤ expReward M (equalSplit budget p) a := by
    by_contra hno
    push_neg at hno
    have := amin_eq_one_of_lt M _ cp hno
    have : αp = 1 := this
    linarith
  have hatt := amin_attained M _ cp (continuousOn_expReward_eq M budget p hp.1 hp.2) hSne
  rw [hR p hp.1 hp.2] at hatt
  have hαpos : 0 < αp := by
    rcases eq_or_lt_of_le (amin_mem_Icc M (equalSplit budget p) cp).1 with h | h
    · exfalso
      have h0 : Hj M p αp = 0 := by
        show Hj M p (amin M (equalSplit budget p) cp) = 0
        rw [← h]; unfold Hj; rw [F_zero M]; exact ordCDF_at_zero _ _ (by omega)
      rw [h0, mul_zero] at hatt; linarith
    · exact h
  refine ⟨hp.1, hpn, hαpos, hαlt, hatt, ?_⟩
  intro m hm
  have hm' := Finset.mem_Icc.mp hm
  by_contra hgt
  push_neg at hgt
  have hgt' : cp < expReward M (equalSplit budget m) αp := by rw [hR m hm'.1 hm'.2]; exact hgt
  obtain ⟨x, hxI, hxa, hx⟩ := exists_left_of_gt
    (continuousOn_expReward_eq M budget m hm'.1 hm'.2) hαpos hαlt.le hgt'
  have h1 := amin_le_of_mem M _ cp x hxI hx.le
  have h2 := hpmin m hm
  have : amin M (equalSplit budget m) cp < αp := lt_of_le_of_lt h1 hxa
  exact absurd h2 (not_le.mpr this)

/-- Above the participation-maximal threshold, rank `p` beats any lower rank per unit budget. -/
theorem Hj_ratio_bound (M : AbilityModel) (budget cp : ℝ) (hcp : 0 < cp)
    (hbudget : cp < budget) (hupper : budget < (M.n : ℝ) * cp) {m : ℕ}
    (hpm : mstarP M budget cp < m) (hmn : m ≤ M.n) {α : ℝ} (hαI : α ∈ Icc (0 : ℝ) 1)
    (hα : amin M (equalSplit budget (mstarP M budget cp)) cp ≤ α) :
    (mstarP M budget cp : ℝ) * Hj M m α ≤ m * Hj M (mstarP M budget cp) α := by
  obtain ⟨hp1, hpn, hαpos, hαlt, hatt, hext⟩ :=
    mstarP_extremal M budget cp hcp hbudget hupper
  set p := mstarP M budget cp with hpdef
  set αp := amin M (equalSplit budget p) cp with hαpdef
  have hB0 : 0 < budget := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hαpI : αp ∈ Icc (0 : ℝ) 1 := ⟨hαpos.le, hαlt.le⟩
  have hm := hext m (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)
  -- `p H_m(αp) ≤ m H_p(αp)`
  have hcmp : (p : ℝ) * Hj M m αp ≤ m * Hj M p αp := by
    have h1 : budget * Hj M m αp ≤ cp * m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0] at hm; linarith
    have h2 : cp * p ≤ budget * Hj M p αp := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0] at hatt; linarith
    have : budget * ((p : ℝ) * Hj M m αp) ≤ budget * (m * Hj M p αp) := by
      nlinarith
    exact le_of_mul_le_mul_left this hB0
  have hHp0 : 0 < Hj M p αp := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0] at hatt
    have : 0 < budget * Hj M p αp := by nlinarith
    exact pos_of_mul_pos_right this hB0.le
  have hratio : Hj M m α * Hj M p αp ≤ Hj M m αp * Hj M p α := by
    unfold Hj
    exact ordCDF_ratio (M.n - 1) (M.n - m) (M.n - p) (by omega) (by omega)
      (F_nonneg M hαpI) (F_mono M hαpI hαI hα) (F_le_one M hαI)
  have hHpα := (Hj_mem M p hαI).1
  have : ((p : ℝ) * Hj M m α) * Hj M p αp ≤ ((m : ℝ) * Hj M p α) * Hj M p αp := by
    calc ((p : ℝ) * Hj M m α) * Hj M p αp = p * (Hj M m α * Hj M p αp) := by ring
      _ ≤ p * (Hj M m αp * Hj M p α) := mul_le_mul_of_nonneg_left hratio hp0.le
      _ = (p * Hj M m αp) * Hj M p α := by ring
      _ ≤ (m * Hj M p αp) * Hj M p α := mul_le_mul_of_nonneg_right hcmp hHpα
      _ = ((m : ℝ) * Hj M p α) * Hj M p αp := by ring
  exact le_of_mul_le_mul_right this hHp0

end InnovContest.Rewards


open MeasureTheory Set Filter Topology

namespace InnovContest.Rewards

theorem continuousOn_aj (M : AbilityModel) (j : ℕ) : ContinuousOn (aj M j) (Icc (0 : ℝ) 1) := by
  unfold aj
  have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (f := fun y => ordPDF (M.n - 1) (M.n - j) M.F M.f y * (1 - M.F y ^ M.n)) (a := 0) (b := 1)
    (by rw [uIcc_of_le zero_le_one]
        exact ((continuousOn_ordPDF M _ _).mul (continuousOn_w M)).integrableOn_compact
          isCompact_Icc)
  rwa [uIcc_of_le zero_le_one] at this

/-- `x^n - y^n ≤ (x^{n-1} - y^{n-1}) (1 + 1/x^{n-2})` for `0 ≤ y ≤ x ≤ 1`, `x > 0`. -/
theorem pow_gap (n : ℕ) (hn : 2 ≤ n) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hx0 : 0 < x) :
    x ^ n - y ^ n ≤ (x ^ (n - 1) - y ^ (n - 1)) * (1 + 1 / x ^ (n - 2)) := by
  have e1 : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have e2 : y ^ n = y * y ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have e3 : x ^ (n - 1) = x * x ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have e4 : y ^ (n - 1) = y * y ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hp2 : 0 < x ^ (n - 2) := pow_pos hx0 _
  have hy2 : y ^ (n - 2) ≤ x ^ (n - 2) := pow_le_pow_left₀ hy hyx _
  have hy1 : y ^ (n - 1) ≤ 1 := pow_le_one₀ hy (hyx.trans hx1)
  have hyn : 0 ≤ y ^ (n - 1) := pow_nonneg hy _
  have hd : 0 ≤ x ^ (n - 1) - y ^ (n - 1) := by
    have := pow_le_pow_left₀ hy hyx (n - 1); linarith
  -- `(x - y) x^{n-2} ≤ x^{n-1} - y^{n-1}`
  have hxy : (x - y) * x ^ (n - 2) ≤ x ^ (n - 1) - y ^ (n - 1) := by
    rw [e3, e4]; nlinarith [mul_le_mul_of_nonneg_left hy2 hy]
  have hxy' : x - y ≤ (x ^ (n - 1) - y ^ (n - 1)) * (1 / x ^ (n - 2)) := by
    rw [mul_one_div, le_div_iff₀ hp2]; exact hxy
  have : x ^ n - y ^ n ≤ (x ^ (n - 1) - y ^ (n - 1)) + (x - y) := by
    rw [e1, e2]
    have : x * x ^ (n - 1) - y * y ^ (n - 1) =
        x * (x ^ (n - 1) - y ^ (n - 1)) + (x - y) * y ^ (n - 1) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hx1 hd, mul_le_mul_of_nonneg_left hy1 (by linarith : 0 ≤ x - y)]
  nlinarith

set_option maxHeartbeats 2000000 in
theorem small_cf_proof (M : AbilityModel) (budget cp : ℝ)
    (hcp : 0 < cp) (hbudget : cp < budget)
    (hupper : budget < (M.n : ℝ) * cp) :
    ∃ c : ℝ, 0 < c ∧ ∀ cf : ℝ, 0 ≤ cf → cf ≤ c →
      IsOptimal M budget cp cf (equalSplit budget 1) := by
  have hn2 := M.hn
  have hn1 : 1 ≤ M.n := by omega
  have hB0 : 0 < budget := by linarith
  have hW : Feasible M.n budget (equalSplit budget 1) :=
    equalSplit_feasible M.n budget hB0.le 1 le_rfl hn1
  obtain ⟨hWpos, hWlt, hWeq⟩ := wta_threshold M budget cp hcp hbudget
  set αW := amin M (equalSplit budget 1) cp with hαW
  have hαWI : αW ∈ Icc (0 : ℝ) 1 := ⟨hWpos.le, hWlt.le⟩
  set qW := M.F αW with hqW
  have hqW0 : 0 < qW := by
    have := F_strictMono M ⟨le_rfl, zero_le_one⟩ hαWI hWpos
    rwa [F_zero M] at this
  -- the constants
  set γ : ℕ → ℝ := fun j => if j = M.n then ∫ t in αW..1, aj M 1 t
    else (∫ t in αW..1, ((j : ℝ) * aj M 1 t - aj M j t)) / j with hγ
  have hγpos : ∀ j ∈ Finset.Icc 2 M.n, 0 < γ j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    simp only [hγ]
    split_ifs with h
    · apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hWlt
      · exact intervalIntegrable_of_Icc (continuousOn_aj M 1) hαWI ⟨zero_le_one, le_rfl⟩
      · intro t ht
        exact aj_one_pos M ⟨hWpos.le.trans ht.1.le, ht.2.le⟩ ht.2
    · have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      apply div_pos _ hj0
      apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hWlt
      · exact intervalIntegrable_of_Icc ((continuousOn_const.mul (continuousOn_aj M 1)).sub
          (continuousOn_aj M j)) hαWI ⟨zero_le_one, le_rfl⟩
      · intro t ht
        have := aj_gap M j hj'.1 (by omega) ⟨hWpos.le.trans ht.1.le, ht.2.le⟩ ht.2
        linarith
  obtain ⟨j0, hj0, hj0min⟩ := Finset.exists_min_image (Finset.Icc 2 M.n) γ
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩⟩
  set κ := γ j0 with hκ
  have hκpos : 0 < κ := hγpos j0 hj0
  set K := (1 + 1 / qW ^ (M.n - 2)) / budget with hK
  have hKpos : 0 < K := by
    rw [hK]; apply div_pos _ hB0
    have : 0 < 1 / qW ^ (M.n - 2) := by positivity
    linarith
  refine ⟨κ / K, div_pos hκpos hKpos, fun cf hcf hcfc => ⟨hW, fun r hr => ?_⟩⟩
  -- reduce to the gap inequality
  by_cases hrW : r = equalSplit budget 1
  · rw [hrW]
  have hG := first_term_wta_proof M budget cp hcp hbudget hupper r hr hrW
  set α := amin M r cp with hαdef
  have hαI : α ∈ Icc (0 : ℝ) 1 := amin_mem_Icc M r cp
  by_cases hcase : αW ≤ α
  · exact (objective_lt_wta M budget cp cf hcf r hG (failProb_mono M _ r cp hcase)).le
  push_neg at hcase
  -- notation for differentials
  set δ : ℕ → ℝ := fun j => r j - r (j + 1) with hδdef
  have hδ0 : ∀ j ∈ Finset.Icc 1 M.n, 0 ≤ δ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have := feasible_antitone M.n budget r hr hj.1 (Nat.le_succ j) (by omega)
    simp only [hδdef]; linarith
  set D2 := ∑ j ∈ Finset.Icc 2 M.n, (j : ℝ) * δ j with hD2
  have habel : ∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * δ j ≤ budget := by
    have := abel_sum r M.n
    rw [hr.2.2.1 (M.n + 1) (by omega), mul_zero, sub_zero] at this
    simp only [hδdef]; rw [this]; exact hr.2.2.2.2
  have hsplit1 : ∑ j ∈ Finset.Icc 1 M.n, (j : ℝ) * δ j = δ 1 + D2 := by
    have : Finset.Icc 1 M.n = insert 1 (Finset.Icc 2 M.n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp), Nat.cast_one, one_mul]
  -- (a) failure-probability gap `≤ K D2`
  have hFP : failProb M (equalSplit budget 1) cp - failProb M r cp ≤ K * D2 := by
    rw [failProb_eq, failProb_eq]
    have hSr : ∃ a ∈ Icc (0 : ℝ) 1, cp ≤ expReward M r a := by
      by_contra hno
      push_neg at hno
      have := amin_eq_one_of_lt M r cp hno
      rw [← hαdef] at this; linarith
    have hRα := amin_attained M r cp (continuousOn_expReward2 M r) hSr
    rw [← hαdef] at hRα
    set qr := M.F α with hqr
    have hR : expReward M r α ≤ budget * qr ^ (M.n - 1) + D2 := by
      rw [expReward_eq_Hj]
      have : Finset.Icc 1 M.n = insert 1 (Finset.Icc 2 M.n) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp), Hj_one]
      have hd1 : δ 1 ≤ budget := by
        have := hδ0 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
        have hD2nn : 0 ≤ D2 := Finset.sum_nonneg fun j hj =>
          mul_nonneg (Nat.cast_nonneg _) (hδ0 j (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩))
        linarith
      have hq := pow_nonneg (F_nonneg M hαI) (M.n - 1)
      have hrest : ∑ j ∈ Finset.Icc 2 M.n, (r j - r (j + 1)) * Hj M j α ≤ D2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hd := hδ0 j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)
        have hH := (Hj_mem M j hαI).2
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        simp only [hδdef] at hd ⊢
        nlinarith
      have : (r 1 - r (1 + 1)) * M.F α ^ (M.n - 1) ≤ budget * M.F α ^ (M.n - 1) :=
        mul_le_mul_of_nonneg_right hd1 hq
      linarith
    have hgap : qW ^ (M.n - 1) - qr ^ (M.n - 1) ≤ D2 / budget := by
      rw [le_div_iff₀ hB0]
      have : budget * qW ^ (M.n - 1) = cp := hWeq
      nlinarith
    have hqr_le : qr ≤ qW := F_mono M hαI hαWI hcase.le
    have := pow_gap M.n hn2 (F_nonneg M hαI) hqr_le (F_le_one M hαWI) hqW0
    have hpos : 0 ≤ 1 + 1 / qW ^ (M.n - 2) := by positivity
    calc qW ^ M.n - qr ^ M.n ≤ (qW ^ (M.n - 1) - qr ^ (M.n - 1)) * (1 + 1 / qW ^ (M.n - 2)) :=
          this
      _ ≤ D2 / budget * (1 + 1 / qW ^ (M.n - 2)) := mul_le_mul_of_nonneg_right hgap hpos
      _ = K * D2 := by rw [hK]; ring
  -- (b) first-term gap `≥ κ D2`
  have hBE : κ * D2 ≤ bestExpected M (equalSplit budget 1) cp - bestExpected M r cp := by
    rw [bestExpected_layer M budget r hr cp, bestExpected_layer M budget _ hW cp, ← hαdef,
      ← hαW]
    have hcW := continuousOn_lam M (equalSplit budget 1) hαWI
    have hcr := continuousOn_lam M r hαI
    rw [← intervalIntegral.integral_sub (iI01 hcW) (iI01 hcr)]
    set g : ℝ → ℝ := fun t => (∫ y in (max t αW)..1,
        sig M (equalSplit budget 1) y * (1 - M.F y ^ M.n)) -
      ∫ y in (max t α)..1, sig M r y * (1 - M.F y ^ M.n) with hg
    have hgc : ContinuousOn g (Icc (0 : ℝ) 1) := hcW.sub hcr
    have hα1 : α < 1 := hcase.trans hWlt
    have hgnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := by
      intro t ht
      have := lam_le M budget cp hcp hbudget r hr hα1 ht
      simp only [hg]; linarith
    -- restrict to `[αW, 1]`
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_Icc hgc ⟨le_rfl, zero_le_one⟩ hαWI)
      (intervalIntegrable_of_Icc hgc hαWI ⟨zero_le_one, le_rfl⟩)]
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..αW, g t :=
      intervalIntegral.integral_nonneg hWpos.le fun t ht => hgnn t ⟨ht.1, ht.2.trans hWlt.le⟩
    set h : ℝ → ℝ := fun t => (∑ j ∈ Finset.Icc 2 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t - aj M j t))
      + M.n * δ M.n * aj M 1 t with hh
    have hcont_h : ContinuousOn h (Icc (0 : ℝ) 1) :=
      (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul
        ((continuousOn_const.mul (continuousOn_aj M 1)).sub (continuousOn_aj M j))).add
        (continuousOn_const.mul (continuousOn_aj M 1))
    have hgh : ∀ t ∈ Icc αW 1, h t ≤ g t := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hWpos.le.trans ht.1, ht.2⟩
      have hsI : max t α ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_right hαI.1, max_le ht.2 hαI.2⟩
      simp only [hg, hh]
      rw [max_eq_left ht.1, sigw_wta M budget htI, sigw_linear M r hsI]
      have hmono : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j (max t α) ≤
          ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j t := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact mul_le_mul_of_nonneg_left (aj_anti M j htI hsI (le_max_left _ _))
          (hδ0 j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩))
      have hdec : budget * aj M 1 t - ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j t =
          (∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t - aj M j t)) +
            aj M 1 t * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) := by
        have : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t - aj M j t) =
            aj M 1 t * ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j -
              ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * aj M j t := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [this]; ring
      have hdrop : ∑ j ∈ Finset.Icc 1 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t - aj M j t) =
          ∑ j ∈ Finset.Icc 2 (M.n - 1), δ j * ((j : ℝ) * aj M 1 t - aj M j t) := by
        have : Finset.Icc 1 (M.n - 1) = insert 1 (Finset.Icc 2 (M.n - 1)) := by
          ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [this, Finset.sum_insert (by simp)]; simp
      have hrest : (M.n : ℝ) * δ M.n ≤ budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j := by
        have := habel
        rw [sum_split_top M.n hn1] at this
        linarith
      have ha1 := aj_nonneg M 1 htI
      have : aj M 1 t * ((M.n : ℝ) * δ M.n) ≤
          aj M 1 t * (budget - ∑ j ∈ Finset.Icc 1 (M.n - 1), (j : ℝ) * δ j) :=
        mul_le_mul_of_nonneg_left hrest ha1
      nlinarith
    have hint_h : ∫ t in αW..1, h t ≤ ∫ t in αW..1, g t :=
      intervalIntegral.integral_mono_on hWlt.le
        (intervalIntegrable_of_Icc hcont_h hαWI ⟨zero_le_one, le_rfl⟩)
        (intervalIntegrable_of_Icc hgc hαWI ⟨zero_le_one, le_rfl⟩) hgh
    -- compute `∫ h`
    have hI1 : ∀ j : ℕ, IntervalIntegrable (fun t => (j : ℝ) * aj M 1 t - aj M j t) volume αW 1 :=
      fun (j : ℕ) => intervalIntegrable_of_Icc ((continuousOn_const.mul (continuousOn_aj M 1)).sub
        (continuousOn_aj M j)) hαWI ⟨zero_le_one, le_rfl⟩
    have hI2 : IntervalIntegrable (fun t => aj M 1 t) volume αW 1 :=
      intervalIntegrable_of_Icc (continuousOn_aj M 1) hαWI ⟨zero_le_one, le_rfl⟩
    have hcomp : ∫ t in αW..1, h t =
        (∑ j ∈ Finset.Icc 2 (M.n - 1), δ j * (∫ t in αW..1, ((j : ℝ) * aj M 1 t - aj M j t))) +
          M.n * δ M.n * ∫ t in αW..1, aj M 1 t := by
      simp only [hh]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_finset_sum,
        intervalIntegral.integral_const_mul]
      · congr 1
        apply Finset.sum_congr rfl; intro j _
        rw [intervalIntegral.integral_const_mul]
      · intro j _; exact (hI1 j).const_mul _
      · exact intervalIntegrable_of_Icc (g := fun t => ∑ j ∈ Finset.Icc 2 (M.n - 1),
          δ j * ((j : ℝ) * aj M 1 t - aj M j t)) (continuousOn_finset_sum _ fun j _ =>
          continuousOn_const.mul ((continuousOn_const.mul (continuousOn_aj M 1)).sub
          (continuousOn_aj M j))) hαWI ⟨zero_le_one, le_rfl⟩
      · exact hI2.const_mul _
    have hlow : κ * D2 ≤ ∫ t in αW..1, h t := by
      rw [hcomp]
      have hD2split : D2 = (∑ j ∈ Finset.Icc 2 (M.n - 1), (j : ℝ) * δ j) + M.n * δ M.n := by
        rw [hD2]
        have e : M.n = M.n - 1 + 1 := by omega
        conv_lhs => rw [e]
        rw [Finset.sum_Icc_succ_top (by omega), ← e]
      rw [hD2split, mul_add, Finset.mul_sum]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hjn : j ≠ M.n := by omega
        have hmin := hj0min j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
        simp only [hγ, if_neg hjn] at hmin
        have hj0' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        have hd := hδ0 j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [le_div_iff₀ hj0'] at hmin
        calc κ * ((j : ℝ) * δ j) = δ j * (κ * j) := by ring
          _ ≤ δ j * ∫ t in αW..1, ((j : ℝ) * aj M 1 t - aj M j t) :=
            mul_le_mul_of_nonneg_left hmin hd
      · have hmin := hj0min M.n (Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩)
        simp only [hγ, if_pos rfl] at hmin
        have hd := hδ0 M.n (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
        have : (0 : ℝ) ≤ M.n * δ M.n := mul_nonneg (Nat.cast_nonneg _) hd
        calc κ * ((M.n : ℝ) * δ M.n) = ((M.n : ℝ) * δ M.n) * κ := by ring
          _ ≤ ((M.n : ℝ) * δ M.n) * ∫ t in αW..1, aj M 1 t :=
            mul_le_mul_of_nonneg_left hmin this
    linarith
  -- conclude
  have hD2nn : 0 ≤ D2 := Finset.sum_nonneg fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (hδ0 j (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩))
  unfold firmObjective
  have h1 : cf * (failProb M (equalSplit budget 1) cp - failProb M r cp) ≤ cf * (K * D2) :=
    mul_le_mul_of_nonneg_left hFP hcf
  have h2 : cf * (K * D2) ≤ κ / K * (K * D2) :=
    mul_le_mul_of_nonneg_right hcfc (mul_nonneg hKpos.le hD2nn)
  have h3 : κ / K * (K * D2) = κ * D2 := by field_simp
  have h4 : cf * failProb M (equalSplit budget 1) cp - cf * failProb M r cp =
      cf * (failProb M (equalSplit budget 1) cp - failProb M r cp) := by ring
  linarith

end InnovContest.Rewards


open InnovContest.Rewards in
theorem solution (M : AbilityModel) (budget cp : ℝ)
    (hcp : 0 < cp) (hbudget : cp < budget)
    (hupper : budget < (M.n : ℝ) * cp) :
    ∃ c : ℝ, 0 < c ∧ ∀ cf : ℝ, 0 ≤ cf → cf ≤ c →
      IsOptimal M budget cp cf (equalSplit budget 1) :=
  small_cf_proof M budget cp hcp hbudget hupper
