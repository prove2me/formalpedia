-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_mem_or_prefix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T11:27:38.777701+00:00
-- url     : https://prove2.me/submissions/d9278222-f2a7-4e0e-868b-8e3cd7ab50e7

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
import Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private noncomputable def wordScale (w : List ℕ) : ℝ :=
  (w.map (fun d => ((d : ℝ) * ((d : ℝ) - 1))⁻¹)).prod

private lemma wordScale_nil : wordScale [] = 1 := rfl

private lemma wordScale_cons (d : ℕ) (w : List ℕ) :
    wordScale (d :: w) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * wordScale w := by
  simp [wordScale]

private lemma wordScale_append_singleton (w : List ℕ) (d : ℕ) :
    wordScale (w ++ [d]) = wordScale w * ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
  simp [wordScale, List.map_append, List.prod_append]

private lemma lurothWord_affine (w : List ℕ) (t : ℝ) :
    lurothWord w t = lurothWord w 0 + wordScale w * t := by
  induction w with
  | nil => simp [lurothWord, wordScale_nil]
  | cons d w' ih =>
    change lurothBranch d (lurothWord w' t) =
      lurothBranch d (lurothWord w' 0) + wordScale (d :: w') * t
    rw [ih, wordScale_cons]
    unfold lurothBranch
    ring

private lemma lurothWord_append_singleton (w : List ℕ) (d : ℕ) (t : ℝ) :
    lurothWord (w ++ [d]) t = lurothWord w (lurothBranch d t) := by
  simp [lurothWord, List.foldr_append]

private lemma wordScale_pos_and_le (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    0 < wordScale w ∧ wordScale w ≤ ((2 : ℝ)⁻¹) ^ w.length := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  induction w with
  | nil => simp [wordScale_nil]
  | cons d w' ih =>
    have hdw : k ≤ d := hw d List.mem_cons_self
    have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    have hd : (3 : ℝ) ≤ (d : ℝ) := le_trans hk_real (by exact_mod_cast hdw)
    have hr_pos : 0 < ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
      exact inv_pos.mpr (by nlinarith)
    have hr_le : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by nlinarith) (by norm_num)]
      nlinarith
    rw [wordScale_cons, List.length_cons, pow_succ']
    exact ⟨mul_pos hr_pos ih'.1, mul_le_mul hr_le ih'.2 ih'.1.le (by norm_num)⟩

private lemma lurothValue_succ (k : ℕ) (hk : 2 ≤ k) (seq : ℕ → ℕ) (hseq : ∀ i, k ≤ seq i) :
    lurothValue seq = lurothBranch (seq 0) (lurothValue (fun i => seq (i + 1))) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i =>
    le_trans hk_real (by exact_mod_cast hseq i)
  let term : ℕ → ℝ := fun i =>
    ((seq i : ℝ) * ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹
  have hprod_ge : ∀ i, (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hn : (2 : ℝ) ≤ (seq n : ℝ) * ((seq n : ℝ) - 1) := by nlinarith [h2_le n]
      exact mul_le_mul ih hn (by norm_num) (le_trans (by positivity) ih)
  have hsum : Summable term := by
    have hg : Summable (fun i : ℕ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hg
    · have hp := lt_of_lt_of_le (by positivity) (hprod_ge i)
      exact inv_nonneg.mpr (mul_pos (by linarith [h2_le i]) hp).le
    · have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by
        rw [mul_inv, inv_pow]
      rw [hpow_eq]
      exact inv_anti₀ (by positivity) (mul_le_mul (h2_le i) (hprod_ge i) (by positivity) (by linarith [h2_le i]))
  have hsplit := hsum.tsum_eq_zero_add
  have ht0 : term 0 = 1 / (seq 0 : ℝ) := by simp [term]
  have hts : (fun i => term (i + 1)) = fun i =>
      ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ *
        ((seq (i + 1) : ℝ) * ∏ j ∈ Finset.range i, (seq (j + 1) : ℝ) * ((seq (j + 1) : ℝ) - 1))⁻¹ := by
    ext i
    dsimp [term]
    rw [Finset.prod_range_succ']
    have hseq0_ne : (seq 0 : ℝ) ≠ 0 := by linarith [h2_le 0]
    have hseq01_ne : (seq 0 : ℝ) - 1 ≠ 0 := by linarith [h2_le 0]
    have hseqi_ne : (seq (i + 1) : ℝ) ≠ 0 := by linarith [h2_le (i + 1)]
    have hprod_ne : (∏ j ∈ Finset.range i, (seq (j + 1) : ℝ) * ((seq (j + 1) : ℝ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj := h2_le (j + 1)
      exact mul_ne_zero (by linarith) (by linarith)
    field_simp
  change ∑' i, term i = lurothBranch (seq 0) (lurothValue (fun i => seq (i + 1)))
  rw [hsplit, ht0, hts, tsum_mul_left]
  rfl

private lemma step_prefix (k : ℕ) (hk : 3 ≤ k) (y : ℝ)
    (hnot : ¬ ∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ y = lurothWord w 0)
    (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d)
    (hy : y ∈ closure (lurothWord w '' lowerDigitSet k)) :
    ∃ d : ℕ, k ≤ d ∧ y ∈ closure (lurothWord (w ++ [d]) '' lowerDigitSet k) := by
  have hk2 : 2 ≤ k := by omega
  have hsc := wordScale_pos_and_le k hk w hw
  have hsub : lurothWord w '' lowerDigitSet k ⊆ Set.Icc (lurothWord w 0) (lurothWord w (diameter k)) := by
    rintro x ⟨z, hz, rfl⟩
    have hz_ioc := lowerDigitSet_subset_Ioc k hk2 hz
    rw [lurothWord_affine w z, lurothWord_affine w (diameter k)]
    exact ⟨by nlinarith [hz_ioc.1, hsc.1], by nlinarith [hz_ioc.2, hsc.1]⟩
  have hy_icc : y ∈ Set.Icc (lurothWord w 0) (lurothWord w (diameter k)) :=
    isClosed_Icc.closure_subset_iff.mpr hsub hy
  have hne : y ≠ lurothWord w 0 := fun heq => hnot ⟨w, hw, heq⟩
  have hy_gt : lurothWord w 0 < y := lt_of_le_of_ne hy_icc.1 (Ne.symm hne)
  let y' : ℝ := (y - lurothWord w 0) / wordScale w
  have hy'_pos : 0 < y' := div_pos (sub_pos.mpr hy_gt) hsc.1
  rw [Metric.mem_closure_iff] at hy
  have hex : ∀ n : ℕ, ∃ x ∈ lurothWord w '' lowerDigitSet k, dist y x < (1 / ((n : ℝ) + 1)) :=
    fun n => hy (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_mem hx_dist using hex
  have hzx : ∀ n : ℕ, ∃ z ∈ lowerDigitSet k, lurothWord w z = x n := fun n => hx_mem n
  choose z hz_mem hzx_eq using hzx
  have hseq : ∀ n : ℕ, ∃ seq : ℕ → ℕ, (∀ i, 2 ≤ seq i ∧ k ≤ seq i) ∧ z n = lurothValue seq :=
    fun n => by simpa [lowerDigitSet, digitSet] using hz_mem n
  choose seq hseq_prop hseq_val using hseq
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter
    have hdenom : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
    rw [div_lt_one hdenom]
    nlinarith
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    refine lt_of_lt_of_le (hx_dist n) ?_
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN.le
    exact_mod_cast Nat.succ_le_succ hn
  have hz_tend : Filter.Tendsto z Filter.atTop (nhds y') := by
    have h1 : Filter.Tendsto (fun n => (x n - lurothWord w 0) / wordScale w) Filter.atTop (nhds y') :=
      (hx_tend.sub_const (lurothWord w 0)).div_const (wordScale w)
    refine h1.congr (fun n => ?_)
    rw [← hzx_eq n, lurothWord_affine, add_sub_cancel_left, mul_div_cancel_left₀ _ hsc.1.ne']
  have hev : ∃ N₀ : ℕ, ∀ n ≥ N₀, y' / 2 < z n :=
    Filter.eventually_atTop.mp (hz_tend (Ioi_mem_nhds (half_lt_self hy'_pos)))
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / y' + 1)
  have hbdd : ∀ n ≥ N₀, seq n 0 ≤ M := by
    intro n hn
    have hzn := hN₀ n hn
    have hsucc := lurothValue_succ k hk2 (seq n) (fun i => (hseq_prop n i).2)
    have htail_mem : lurothValue (fun i => seq n (i + 1)) ∈ lowerDigitSet k :=
      ⟨fun i => seq n (i + 1), fun i => hseq_prop n (i + 1), rfl⟩
    have htail_ioc := lowerDigitSet_subset_Ioc k hk2 htail_mem
    have hs0 : (3 : ℝ) ≤ (seq n 0 : ℝ) := le_trans hk_real (by exact_mod_cast (hseq_prop n 0).2)
    have hs0_pos : (0 : ℝ) < (seq n 0 : ℝ) := by linarith
    have hs01_pos : (0 : ℝ) < (seq n 0 : ℝ) - 1 := by linarith
    have hzn_le : z n ≤ 1 / ((seq n 0 : ℝ) - 1) := by
      rw [hseq_val n, hsucc]
      unfold lurothBranch
      have h1 : ((seq n 0 : ℝ) * ((seq n 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq n (i + 1)) ≤
          ((seq n 0 : ℝ) * ((seq n 0 : ℝ) - 1))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (le_trans htail_ioc.2 hdiam_lt_one.le) (inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le)
      have h2 : 1 / (seq n 0 : ℝ) + ((seq n 0 : ℝ) * ((seq n 0 : ℝ) - 1))⁻¹ * 1 = 1 / ((seq n 0 : ℝ) - 1) := by
        have ha : (seq n 0 : ℝ) ≠ 0 := hs0_pos.ne'
        have hb : (seq n 0 : ℝ) - 1 ≠ 0 := hs01_pos.ne'
        field_simp
        ring
      linarith
    have hlt : y' / 2 < 1 / ((seq n 0 : ℝ) - 1) := lt_of_lt_of_le hzn hzn_le
    have hlt2 : (seq n 0 : ℝ) - 1 < 2 / y' := by
      rw [lt_div_iff₀ hy'_pos]
      have := (lt_div_iff₀ hs01_pos).mp hlt
      linarith
    have hlt3 : (seq n 0 : ℝ) < (M : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hlt3)
  let f : ℕ → Fin (M + 1) := fun m => ⟨seq (m + N₀) 0, Nat.lt_succ_of_le (hbdd (m + N₀) (Nat.le_add_left _ _))⟩
  obtain ⟨d_fin, hd_inf⟩ := Finite.exists_infinite_fiber f
  refine ⟨d_fin.val, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hd_inf.nonempty
    have hval : d_fin.val = seq (m + N₀) 0 := by
      have := congrArg Fin.val hm
      exact this.symm
    rw [hval]
    exact (hseq_prop (m + N₀) 0).2
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_tend ε hε
    obtain ⟨m, hm_eq, hm_gt⟩ := (Set.infinite_coe_iff.mp hd_inf).exists_gt N₁
    let n := m + N₀
    have hn_ge : N₁ ≤ n := le_trans hm_gt.le (Nat.le_add_right _ _)
    have hdist : dist y (x n) < ε := by
      rw [dist_comm]
      exact hN₁ n hn_ge
    have hd_eq : seq n 0 = d_fin.val := congrArg Fin.val hm_eq
    have htail_mem : lurothValue (fun i => seq n (i + 1)) ∈ lowerDigitSet k :=
      ⟨fun i => seq n (i + 1), fun i => hseq_prop n (i + 1), rfl⟩
    have hxn_mem : x n ∈ lurothWord (w ++ [d_fin.val]) '' lowerDigitSet k := by
      refine ⟨lurothValue (fun i => seq n (i + 1)), htail_mem, ?_⟩
      rw [lurothWord_append_singleton, ← hd_eq, ← lurothValue_succ k hk2 (seq n) (fun i => (hseq_prop n i).2),
        ← hseq_val n, hzx_eq n]
    exact ⟨x n, hxn_mem, hdist⟩

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∀ y ∈ closure (lowerDigitSet k),
      y ∈ lowerDigitSet k ∨ ∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ y = lurothWord w 0 := by
  intro y hy
  by_cases hnot : ∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ y = lurothWord w 0
  · exact Or.inr hnot
  · left
    let P : List ℕ → Prop := fun w =>
      (∀ d ∈ w, k ≤ d) ∧ y ∈ closure (lurothWord w '' lowerDigitSet k)
    have hP0 : P [] := ⟨by simp, by
      have himg : lurothWord [] '' lowerDigitSet k = lowerDigitSet k := by ext x; simp [lurothWord]
      rw [himg]
      exact hy⟩
    have hstep : ∀ w, P w → ∃ d : ℕ, P (w ++ [d]) := by
      intro w ⟨hw, hyw⟩
      obtain ⟨d, hd, hyd⟩ := step_prefix k hk y hnot w hw hyw
      refine ⟨d, ⟨fun x hx => ?_, hyd⟩⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hw x hx
      · simp at hx; subst hx; exact hd
    let pref : ∀ n : ℕ, { w : List ℕ // w.length = n ∧ P w } :=
      Nat.rec ⟨[], rfl, hP0⟩ (fun n prev =>
        let d := Classical.choose (hstep prev.val prev.2.2)
        let hd := Classical.choose_spec (hstep prev.val prev.2.2)
        ⟨prev.val ++ [d], by simp [prev.2.1], hd⟩)
    let seq : ℕ → ℕ := fun n => Classical.choose (hstep (pref n).val (pref n).2.2)
    have hpref_succ : ∀ n, (pref (n + 1)).val = (pref n).val ++ [seq n] := fun _ => rfl
    have hseq_ge : ∀ n, k ≤ seq n := by
      intro n
      have hmem : seq n ∈ (pref (n + 1)).val := by
        rw [hpref_succ]
        exact List.mem_append_right _ List.mem_cons_self
      exact (pref (n + 1)).2.2.1 (seq n) hmem
    have hscale_eq : ∀ n, wordScale (pref n).val =
        (∏ j ∈ Finset.range n, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹ := by
      intro n
      induction n with
      | zero => simp [pref, wordScale_nil]
      | succ n ih =>
        rw [hpref_succ, wordScale_append_singleton, ih, Finset.prod_range_succ, ← mul_inv]
    let term : ℕ → ℝ := fun i =>
      ((seq i : ℝ) * ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹
    have hword_eq : ∀ n, lurothWord (pref n).val 0 = ∑ i ∈ Finset.range n, term i := by
      intro n
      induction n with
      | zero => simp [pref, lurothWord]
      | succ n ih =>
        rw [hpref_succ, lurothWord_append_singleton, lurothWord_affine, ih, Finset.sum_range_succ]
        unfold lurothBranch
        rw [hscale_eq n]
        simp [term]
    have hk2 : 2 ≤ k := by omega
    have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by
      have h1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h2 : (k : ℝ) ≤ (seq i : ℝ) := by exact_mod_cast hseq_ge i
      linarith
    have hprod_ge : ∀ i, (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1) := by
      intro i
      induction i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hn : (2 : ℝ) ≤ (seq n : ℝ) * ((seq n : ℝ) - 1) := by nlinarith [h2_le n]
        exact mul_le_mul ih hn (by norm_num) (le_trans (by positivity) ih)
    have hsum : Summable term := by
      have hg : Summable (fun i : ℕ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
      refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hg
      · have hp := lt_of_lt_of_le (by positivity) (hprod_ge i)
        exact inv_nonneg.mpr (mul_pos (by linarith [h2_le i]) hp).le
      · have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by
          rw [mul_inv, inv_pow]
        rw [hpow_eq]
        exact inv_anti₀ (by positivity) (mul_le_mul (h2_le i) (hprod_ge i) (by positivity) (by linarith [h2_le i]))
    have htend_val : Filter.Tendsto (fun n => lurothWord (pref n).val 0) Filter.atTop (nhds (lurothValue seq)) := by
      change Filter.Tendsto (fun n => lurothWord (pref n).val 0) Filter.atTop (nhds (∑' i, term i))
      simpa [hword_eq] using hsum.hasSum.tendsto_sum_nat
    have htend_y : Filter.Tendsto (fun n => lurothWord (pref n).val 0) Filter.atTop (nhds y) := by
      have hdist_le : ∀ n, dist (lurothWord (pref n).val 0) y ≤ ((2 : ℝ)⁻¹) ^ n * diameter k := by
        intro n
        have hP := (pref n).2.2
        have hsc := wordScale_pos_and_le k hk (pref n).val hP.1
        have hsub : lurothWord (pref n).val '' lowerDigitSet k ⊆
            Set.Icc (lurothWord (pref n).val 0) (lurothWord (pref n).val (diameter k)) := by
          rintro x ⟨z, hz, rfl⟩
          have hz_ioc := lowerDigitSet_subset_Ioc k hk2 hz
          rw [lurothWord_affine _ z, lurothWord_affine _ (diameter k)]
          exact ⟨by nlinarith [hz_ioc.1, hsc.1], by nlinarith [hz_ioc.2, hsc.1]⟩
        have hy_icc := isClosed_Icc.closure_subset_iff.mpr hsub hP.2
        rw [lurothWord_affine _ (diameter k)] at hy_icc
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hy_icc.1])]
        have hdiam_nonneg : 0 ≤ diameter k := by
          unfold diameter
          have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          exact div_nonneg (by linarith) (by nlinarith)
        calc
          -(lurothWord (pref n).val 0 - y) = y - lurothWord (pref n).val 0 := by ring
          _ ≤ wordScale (pref n).val * diameter k := by linarith [hy_icc.2]
          _ ≤ ((2 : ℝ)⁻¹) ^ (pref n).val.length * diameter k := mul_le_mul_of_nonneg_right hsc.2 hdiam_nonneg
          _ = ((2 : ℝ)⁻¹) ^ n * diameter k := by rw [(pref n).2.1]
      have hzero : Filter.Tendsto (fun n => ((2 : ℝ)⁻¹) ^ n * diameter k) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (diameter k)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hzero (Iio_mem_nhds hε))
      exact ⟨N, fun n hn => lt_of_le_of_lt (hdist_le n) (hN n hn)⟩
    have hy_eq : y = lurothValue seq := tendsto_nhds_unique htend_y htend_val
    refine ⟨seq, fun i => ⟨by have := hseq_ge i; omega, hseq_ge i⟩, hy_eq⟩
