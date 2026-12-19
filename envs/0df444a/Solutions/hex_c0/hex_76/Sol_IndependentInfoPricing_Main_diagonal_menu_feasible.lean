-- Prove2me | solution 1 for IndependentInfoPricing.Main.diagonal_menu_feasible
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:48.605172+00:00
-- url     : https://prove2.me/submissions/9f351737-db08-4d62-b647-eee96706cd60

import Definitions.hex_31.hex_3a.Def_IndependentInfoPricing_Main_Diagonal

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma menu_implementation {M : Menu ι} (hm : ValidMenu M) : ImplementsMenu M := by
  obtain ⟨d, hd, h⟩ := select_best true M ⟨_, hm.1.1⟩
  refine ⟨⟨fun v => (d v).1, fun v => (d v).2⟩, ⟨⟨hd.fst.comp measurable_subtype_coe,
    hd.snd.comp measurable_subtype_coe, fun v _ => hm.2 _ (h v).1⟩, ?_, ?_⟩, ?_⟩
  · intro v _
    apply le_trans _ ((h v).2 _ hm.1.1).1
    change outside v ≤ binaryValue v 0 - 0
    rw [sub_zero, outside, max_comm]
    exact le_max_right _ _
  · intro v _ w _
    exact ((h v).2 _ (h w).1).1
  · intro v
    obtain ⟨hv, hp⟩ := best_spec (h v).1 (h v).2
    exact ⟨(h v).1, hv.symm, hp.symm⟩

variable {k n : ℕ}

private lemma growth (hk : 1 ≤ k) : 1 < growthR k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold growthR; linarith [one_div_pos.mpr hp]

private lemma largeA (hk : 1 ≤ k) : 2 < baseA k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : 2 < Real.exp 1) (Real.exp_le_exp.mpr hk')

private lemma largeB (hk : 1 ≤ k) : 2 * baseA k < baseB k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : baseB k = baseA k * Real.exp 1 := by
    rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
      show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp, Real.exp_add]
  rw [he, mul_comm 2]
  exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)

private lemma sigma_bounds (hk : 1 ≤ k) : 1/2 ≤ sigma k ∧ sigma k < 1 := by
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  rw [sigma, le_div_iff₀ hb, div_lt_one hb]
  constructor <;> linarith [largeA hk, largeB hk]

private def slopeD (k i : ℕ) := (baseA k - 1) / (baseB k - 1) *
    (baseA k) ^ (-(growthR k - 1) * (i : ℝ))

private lemma slope_pos (hk : 1 ≤ k) (i : ℕ) : 0 < slopeD k i := by
  have ha := largeA hk
  have hb := largeB hk
  exact mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

private lemma slope_anti (hk : 1 ≤ k) : StrictAnti (slopeD k) := by
  intro i j hij
  have ha := largeA hk
  have hb := largeB hk
  have hn : -(growthR k - 1) < 0 := by linarith [growth hk]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by linarith)
    (mul_lt_mul_of_neg_left (by exact_mod_cast hij) hn)) (div_pos (by linarith) (by linarith))

private lemma slope_le (hk : 1 ≤ k) (i : ℕ) : slopeD k i ≤ 1 := by
  apply (slope_anti hk).antitone (Nat.zero_le i) |>.trans
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  simp only [slopeD, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, div_le_one hb]
  linarith [largeA hk, largeB hk]

private lemma diag_eq (hk : 1 ≤ k) (i : ℕ) :
    baseB k ^ i * slopeD k i = (baseA k - 1) / (baseB k - 1) * baseA k ^ i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have he : baseB k ^ i * (baseA k) ^ (-(growthR k - 1) * (i : ℝ)) = baseA k ^ i := by
    rw [baseB, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_add ha,
      show growthR k * (i:ℝ) + -(growthR k - 1) * (i:ℝ) = i by ring, Real.rpow_natCast]
  rw [slopeD, mul_left_comm, he]

private lemma diag_peak (hk : 1 ≤ k) (j : ℕ) :
    let F := fun i : ℕ => baseA k ^ i - baseB k ^ i * slopeD k j
    F j = sigma k * baseA k ^ j ∧ (∀ i, F i ≤ F j) ∧ (∀ i, i < j → F i < F j) := by
  intro F
  have ha := largeA hk
  have hb := largeB hk
  have hb' : 0 < baseB k - 1 := by linarith
  have diff (i : ℕ) : F (i+1) - F i =
      (baseB k - 1) * baseB k ^ i * (slopeD k i - slopeD k j) := by
    have he := diag_eq hk i
    have hge : (baseB k - 1) * (baseB k ^ i * slopeD k i) = (baseA k - 1) * baseA k ^ i := by
      rw [he]; field_simp
    unfold F
    rw [pow_succ, pow_succ]
    linear_combination -hge
  have hpos (i : ℕ) : 0 < (baseB k - 1) * baseB k ^ i :=
    mul_pos hb' (pow_pos (by linarith) _)
  have left (i : ℕ) (hi : i < j) : F i < F j := by
    have hinc (x : ℕ) (hx : x < j) : F x < F (x+1) := by
      rw [← sub_pos, diff]
      exact mul_pos (hpos x) (sub_pos.mpr (slope_anti hk hx))
    apply (hinc i hi).trans_le
    exact Nat.decreasingInduction (motive := fun m _ => F m ≤ F j)
      (fun m hm ih => (hinc m hm).le.trans ih) le_rfl hi
  refine ⟨?_, ?_, left⟩
  · unfold F
    rw [diag_eq hk, sigma]
    field_simp
    ring
  intro i
  rcases lt_or_ge i j with h | h
  · exact (left i h).le
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ ih
    rw [← sub_nonpos, diff]
    exact mul_nonpos_of_nonneg_of_nonpos (hpos i).le (sub_nonpos.mpr ((slope_anti hk).antitone hi))

private lemma price_pos (hk : 1 ≤ k) (n i : ℕ) : 0 < diagonalPrice k n i := by
  have ha : 0 < baseA k := Real.exp_pos _
  have hs : 0 < sigma k := by linarith [(sigma_bounds hk).1]
  unfold diagonalPrice; split <;> positivity

private lemma price_le (hk : 1 ≤ k) {i j : ℕ} (hji : j ≤ i) :
    diagonalPrice k n j ≤ diagonalPrice k n i := by
  have ha : 1 < baseA k := by linarith [largeA hk]
  have hs : 0 ≤ sigma k := by linarith [(sigma_bounds hk).1]
  unfold diagonalPrice
  split_ifs with a b b
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hji) hs
  · exact (mul_le_of_le_one_left (pow_nonneg (le_trans zero_le_one ha.le) _)
      (sigma_bounds hk).2.le).trans (pow_le_pow_right₀ ha.le a.le)
  · omega
  · exact le_rfl

private lemma allocB (hk : 1 ≤ k) (n i : ℕ) :
    diagonalAllocation k n i 1 ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : i < n
  · simpa [diagonalAllocation,h,slopeD] using
      (show slopeD k i ∈ Set.Icc (0:ℝ) 1 from ⟨(slope_pos hk i).le, slope_le hk i⟩)
  · simp [diagonalAllocation,h]

private lemma validD (hk : 1 ≤ k) (n : ℕ) : ValidMenu (diagonalMenu k n) := by
  classical
  refine ⟨by simp [HasFree, diagonalMenu], ?_⟩
  intro e he
  rw [diagonalMenu, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at he
  rcases he with ⟨i, _, rfl⟩ | rfl | rfl
  · refine ⟨(price_pos hk _ _).le, fun j => ?_⟩
    fin_cases j
    · simp [diagonalAllocation]
    · exact allocB hk n i
  · simp
  · simp

private lemma ordinaryD (hk : 1 ≤ k) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    let u := baseA k ^ i - baseB k ^ i * diagonalAllocation k n j 1 - diagonalPrice k n j
    u ≤ 0 ∧ (u = 0 → j ≤ i) ∧ (i = j → u = 0) := by
  intro u
  rcases hj.eq_or_lt with rfl | hj'
  · have h : u = baseA k ^ i - baseA k ^ j := by simp [u, diagonalPrice, diagonalAllocation]
    rw [h]
    have ha : 1 < baseA k := by linarith [largeA hk]
    refine ⟨sub_nonpos.mpr (pow_le_pow_right₀ ha.le hi), ?_, by rintro rfl; ring⟩
    intro he
    exact le_of_not_gt fun hij => (sub_neg.mpr (pow_lt_pow_right₀ ha hij)).ne he
  · obtain ⟨he, hle, hlt⟩ := diag_peak hk j
    have h : u = (baseA k ^ i - baseB k ^ i * slopeD k j) -
        (baseA k ^ j - baseB k ^ j * slopeD k j) := by
      dsimp only at he
      rw [he]; simp [u, diagonalPrice, diagonalAllocation, hj', slopeD]
    rw [h]
    exact ⟨sub_nonpos.mpr (hle i), fun heq => le_of_not_gt fun hij =>
      (sub_neg.mpr (hlt i hij)).ne heq, by rintro rfl; ring⟩

private lemma utilityD (hk : 1 ≤ k) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    let u := binaryValue (diagonalType k i) (diagonalAllocation k n j) - diagonalPrice k n j
    u ≤ 0 ∧ (u = 0 → j ≤ i) ∧ (i = j → u = 0) := by
  intro u
  let z := baseA k ^ i - baseB k ^ i * diagonalAllocation k n j 1
  have ha : 0 < baseA k := Real.exp_pos _
  have hab : baseA k ≤ baseB k := by linarith [largeB hk]
  have hv : (∑ r, diagonalType k i r) ≤ 0 := by
    simp [diagonalType, Fin.sum_univ_two]
    exact pow_le_pow_left₀ ha.le hab i
  have hw : dot (diagonalType k i) (1-diagonalAllocation k n j) ≤ 0 := by
    have hh := mul_nonneg (pow_nonneg (ha.le.trans hab) i) (sub_nonneg.mpr (allocB hk n j).2)
    simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.one_apply]
    simp [diagonalType, diagonalAllocation] at hh ⊢
    linarith
  have hz : dot (diagonalType k i) (diagonalAllocation k n j) = z := by
    by_cases hjn : j < n <;> simp [z, dot, Fin.sum_univ_two, diagonalType, diagonalAllocation, sub_eq_add_neg, hjn]
  have he : u = max z 0 - diagonalPrice k n j := by
    unfold u binaryValue
    rw [hz, max_eq_right hv, max_assoc, max_eq_right hw]
  obtain ⟨hl,hj',hi'⟩ := ordinaryD hk hi hj
  have hp := price_pos hk n j
  rw [he]
  change z - diagonalPrice k n j ≤ 0 at hl
  rcases le_total 0 z with h | h
  · rw [max_eq_left h]; exact ⟨hl,hj',hi'⟩
  · rw [max_eq_right h]
    refine ⟨by linarith, by intro h; exfalso; linarith, ?_⟩
    intro heq
    have hzero : z - diagonalPrice k n j = 0 := hi' heq
    linarith

theorem solution (k n : ℕ) (h : FamilyParameters k n) :
    ValidMenu (diagonalMenu k n) ∧ ImplementsMenu (diagonalMenu k n) ∧
    ∀ i ∈ Finset.Icc 1 n,
      binaryValue (diagonalType k i) (diagonalAllocation k n i) - diagonalPrice k n i = 0 ∧
      outside (diagonalType k i) ≤ 0 ∧
      (∀ e ∈ diagonalMenu k n,
        binaryValue (diagonalType k i) e.1 - e.2 ≤ 0) ∧
      menuPayment true (diagonalMenu k n) (diagonalType k i) = diagonalPrice k n i := by
  classical
  have hk := h.1
  have hm := validD hk n
  refine ⟨hm, menu_implementation hm, ?_⟩
  intro i hi
  have hin := (Finset.mem_Icc.mp hi).2
  have hu := (utilityD hk hin hin).2.2 rfl
  have ha : 0 < baseA k := Real.exp_pos _
  have hab : baseA k ≤ baseB k := by linarith [largeB hk]
  have hv : (∑ r, diagonalType k i r) ≤ 0 := by
    simp [diagonalType, Fin.sum_univ_two]
    exact pow_le_pow_left₀ ha.le hab i
  let d := (diagonalAllocation k n i, diagonalPrice k n i)
  have hd : d ∈ diagonalMenu k n := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have he : payoff true (diagonalType k i) d = 0 := hu
  have hfree (v : Values (Fin 2)) (h : (∑ j, v j) ≤ 0) :
      binaryValue v 0 = 0 ∧ binaryValue v 1 = 0 := by
    rw [Fin.sum_univ_two] at h
    simp [binaryValue, dot, max_eq_left h, max_eq_right h, h]
  have hbest (e : Values (Fin 2) × ℝ) (he' : e ∈ diagonalMenu k n) :
      prefers true (diagonalType k i) e d := by
    rw [prefers, he]
    rw [diagonalMenu, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at he'
    rcases he' with ⟨j,hj,rfl⟩ | rfl | rfl
    · obtain ⟨hle, htie, _⟩ := utilityD hk hin (Finset.mem_Icc.mp hj).2
      exact ⟨hle, fun heq => price_le hk (htie heq)⟩
    · exact ⟨by simp [payoff, (hfree _ hv).1], fun _ => (price_pos hk n i).le⟩
    · exact ⟨by simp [payoff, (hfree _ hv).2], fun _ => (price_pos hk n i).le⟩
  exact ⟨hu, max_le le_rfl hv, fun e he' => (hbest _ he').1.trans he.le,
    (best_spec hd hbest).2⟩
