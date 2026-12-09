-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_gapPresentation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T12:50:43.394426+00:00
-- url     : https://prove2.me/submissions/5a4406cb-e32c-45e7-813f-47a1a358543b

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private noncomputable def lurothBranch' (d : ℕ) (t : ℝ) : ℝ :=
  1 / (d : ℝ) + ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * t

private noncomputable def lurothWord' (w : List ℕ) (t : ℝ) : ℝ :=
  w.foldr lurothBranch' t

private noncomputable def wordScale (w : List ℕ) : ℝ :=
  (w.map (fun d => ((d : ℝ) * ((d : ℝ) - 1))⁻¹)).prod

private lemma wordScale_nil : wordScale [] = 1 := rfl

private lemma wordScale_cons (d : ℕ) (w : List ℕ) :
    wordScale (d :: w) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * wordScale w := by
  simp [wordScale]

private lemma wordScale_append_singleton (w : List ℕ) (d : ℕ) :
    wordScale (w ++ [d]) = wordScale w * ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
  simp [wordScale, List.map_append, List.prod_append]

private lemma lurothWord'_affine (w : List ℕ) (t : ℝ) :
    lurothWord' w t = lurothWord' w 0 + wordScale w * t := by
  induction w with
  | nil => simp [lurothWord', wordScale_nil]
  | cons d w' ih =>
    change lurothBranch' d (lurothWord' w' t) =
      lurothBranch' d (lurothWord' w' 0) + wordScale (d :: w') * t
    rw [ih, wordScale_cons]
    unfold lurothBranch'
    ring

private lemma lurothWord'_append_singleton (w : List ℕ) (d : ℕ) (t : ℝ) :
    lurothWord' (w ++ [d]) t = lurothWord' w (lurothBranch' d t) := by
  simp [lurothWord', List.foldr_append]

private lemma wordScale_pos_and_le (w : List ℕ) (hw : ∀ d ∈ w, 2 ≤ d) :
    0 < wordScale w ∧ wordScale w ≤ ((2 : ℝ)⁻¹) ^ w.length := by
  induction w with
  | nil => simp [wordScale_nil]
  | cons d w' ih =>
    have hdw : 2 ≤ d := hw d List.mem_cons_self
    have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdw
    have hr_pos : 0 < ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := inv_pos.mpr (by nlinarith)
    have hr_le : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by nlinarith) (by norm_num)]
      nlinarith
    rw [wordScale_cons, List.length_cons, pow_succ']
    exact ⟨mul_pos hr_pos ih'.1, mul_le_mul hr_le ih'.2 ih'.1.le (by norm_num)⟩

private lemma lurothValue_succ (seq : ℕ → ℕ) (hseq : ∀ i, 2 ≤ seq i) :
    lurothValue seq = lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) := by
  have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by exact_mod_cast hseq i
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
  change ∑' i, term i = lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1)))
  rw [hsplit, ht0, hts, tsum_mul_left]
  rfl

private lemma const_m_lurothValue (m : ℕ) (hm : 2 ≤ m) :
    lurothValue (fun _ => m) = diameter m := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hdenom_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) - 1 := by nlinarith
  let r : ℝ := ((m : ℝ) * ((m : ℝ) - 1))⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (mul_pos hm_pos hm1_pos).le
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  let term : ℕ → ℝ := fun i =>
    ((m : ℝ) * ∏ j ∈ Finset.range i, (m : ℝ) * ((m : ℝ) - 1))⁻¹
  have hterm : ∀ i, term i = (m : ℝ)⁻¹ * r ^ i := by
    intro i
    dsimp [term, r]
    rw [Finset.prod_const, Finset.card_range, mul_inv, inv_pow]
  change ∑' i, term i = diameter m
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
  unfold diameter
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hdenom_ne : (m : ℝ) * ((m : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
  dsimp [r]
  field_simp

private lemma lurothBranch'_one {d : ℕ} (hd : 2 ≤ d) :
    lurothBranch' d 1 = 1 / ((d : ℝ) - 1) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold lurothBranch'
  field_simp
  ring

private lemma lurothBranch'_k_diam (k : ℕ) (hk : 2 ≤ k) :
    lurothBranch' k (diameter k) = diameter k := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hdenom_ne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := by nlinarith
  unfold lurothBranch' diameter
  field_simp
  ring

private lemma diameter_pos_and_lt_one (k : ℕ) (hk : 3 ≤ k) :
    0 < diameter k ∧ diameter k < 1 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  unfold diameter
  exact ⟨div_pos (by linarith) hdenom_pos, (div_lt_one hdenom_pos).mpr (by nlinarith)⟩

private lemma lurothBranch'_maps_Icc_lower (k : ℕ) (hk : 3 ≤ k) (d : ℕ) (hd : k ≤ d)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (diameter k)) :
    lurothBranch' d t ∈ Set.Icc 0 (diameter k) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge_k : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hdiam := diameter_pos_and_lt_one k hk
  have h0 : 0 ≤ lurothBranch' d t := by
    unfold lurothBranch'
    have := mul_nonneg (inv_nonneg.mpr (mul_pos hd_pos hd1_pos).le) ht.1
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hd_pos.le]
  have h1 : lurothBranch' d t ≤ lurothBranch' d (diameter k) := by
    unfold lurothBranch'
    linarith [mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr (mul_pos hd_pos hd1_pos).le)]
  have h2 : lurothBranch' d (diameter k) ≤ diameter k := by
    nth_rw 2 [← lurothBranch'_k_diam k (by omega)]
    unfold lurothBranch'
    have hinv1 : 1 / (d : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hd_ge_k
    have hinv2 : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ ≤ ((k : ℝ) * ((k : ℝ) - 1))⁻¹ :=
      inv_anti₀ (mul_pos hk_pos hk1_pos) (mul_le_mul hd_ge_k (by linarith) hk1_pos.le hd_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
    linarith
  exact ⟨h0, le_trans h1 h2⟩

private lemma lurothWord'_maps_Icc_lower (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ c ∈ w, k ≤ c)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (diameter k)) :
    lurothWord' w t ∈ Set.Icc 0 (diameter k) := by
  induction w with
  | nil => simpa [lurothWord'] using ht
  | cons c w' ih =>
    have hc := hw c List.mem_cons_self
    exact lurothBranch'_maps_Icc_lower k hk c hc (ih (fun x hx => hw x (List.mem_cons_of_mem c hx)))

private lemma lurothWord'_mem_lower (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d)
    {z : ℝ} (hz : z ∈ lowerDigitSet k) : lurothWord' w z ∈ lowerDigitSet k := by
  induction w with
  | nil => simpa [lurothWord'] using hz
  | cons d w' ih =>
    have hdw := hw d List.mem_cons_self
    have hz' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    rcases hz' with ⟨seq, hseq, hval⟩
    refine ⟨fun i => match i with | 0 => d | i + 1 => seq i, fun i => ?_, ?_⟩
    · cases i with
      | zero => exact ⟨by dsimp; omega, hdw⟩
      | succ i => exact hseq i
    · change lurothWord' (d :: w') z = lurothValue _
      change lurothBranch' d (lurothWord' w' z) = _
      rw [hval]
      symm
      exact lurothValue_succ _ (fun i => by
        cases i with
        | zero => dsimp; omega
        | succ i => exact (hseq i).1)

private lemma lurothWord'_zero_mem_closure_lower (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    lurothWord' w 0 ∈ closure (lowerDigitSet k) := by
  have hsc := wordScale_pos_and_le w (fun d hd => by have := hw d hd; omega)
  have htend_diam : Filter.Tendsto (fun m : ℕ => diameter (m + k)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun m : ℕ => (m + k : ℕ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_add_atTop_nat k
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp this)
    have hle : ∀ m : ℕ, 0 ≤ diameter (m + k) ∧ diameter (m + k) ≤ 2 * ((m + k : ℕ) : ℝ)⁻¹ := by
      intro m
      have hm_ge : (3 : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + k)
      have hdenom_pos : 0 < ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) - 1) - 1 := by nlinarith
      unfold diameter
      refine ⟨div_nonneg (by linarith) hdenom_pos.le, ?_⟩
      rw [div_le_iff₀ hdenom_pos]
      have : ((m + k : ℕ) : ℝ) * (2 * ((m + k : ℕ) : ℝ)⁻¹) = 2 := by
        have hne : ((m + k : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp
      nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv.const_mul 2) (fun m => (hle m).1) (fun m => (hle m).2)
  have htend_word : Filter.Tendsto (fun m : ℕ => lurothWord' w (diameter (m + k))) Filter.atTop
      (nhds (lurothWord' w 0)) := by
    have heq : (fun m : ℕ => lurothWord' w (diameter (m + k))) =
        fun m => lurothWord' w 0 + wordScale w * diameter (m + k) := by
      ext m; exact lurothWord'_affine w (diameter (m + k))
    rw [heq]
    simpa using (tendsto_const_nhds.add (htend_diam.const_mul (wordScale w)))
  refine mem_closure_of_tendsto htend_word (Filter.Eventually.of_forall fun m => ?_)
  apply lurothWord'_mem_lower k hk w hw
  refine ⟨fun _ => m + k, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
  exact (const_m_lurothValue (m + k) (by omega)).symm

private lemma lurothWord'_image_Icc (w : List ℕ) (hw : ∀ c ∈ w, 2 ≤ c) (a b : ℝ) :
    Set.Icc (lurothWord' w a) (lurothWord' w b) = lurothWord' w '' Set.Icc a b := by
  have hsc := (wordScale_pos_and_le w hw).1
  ext y
  simp only [Set.mem_Icc, Set.mem_image]
  constructor
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y - lurothWord' w 0) / wordScale w, ⟨?_, ?_⟩, ?_⟩
    · rw [lurothWord'_affine w a] at hy1; rw [le_div_iff₀ hsc]; linarith
    · rw [lurothWord'_affine w b] at hy2; rw [div_le_iff₀ hsc]; linarith
    · rw [lurothWord'_affine w _]; have hne : wordScale w ≠ 0 := hsc.ne'; field_simp; ring
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [lurothWord'_affine w a, lurothWord'_affine w t, lurothWord'_affine w b]
    exact ⟨by nlinarith, by nlinarith⟩

-- Enumeration of (w, d) with all digits of w ≥ k and d ≥ k, by total weight
-- weight (w, d) = w.length + (w.map (· - k)).sum + (d - k)
private def wordsOfWeight (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | W + 1 =>
    (List.range (W + 1)).flatMap fun s =>
      let c := k + s
      (wordsOfWeight k (W - s)).map fun w => c :: w

private lemma mem_wordsOfWeight (k W : ℕ) (w : List ℕ) :
    w ∈ wordsOfWeight k W ↔ (∀ c ∈ w, k ≤ c) ∧ w.length + (w.map (· - k)).sum = W := by
  induction W using Nat.strong_induction_on generalizing w with
  | h W ih =>
    cases W with
    | zero =>
      simp only [wordsOfWeight, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hsum⟩
        have hlen : w.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero hlen
    | succ W =>
      simp only [wordsOfWeight, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨s, hs, w', hw', rfl⟩
        have hlt : W - s < W + 1 := by omega
        obtain ⟨hw', hsum'⟩ := (ih (W - s) hlt w').mp hw'
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact hw' x hx
        · simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      · rintro ⟨hw, hsum⟩
        cases w with
        | nil => simp at hsum
        | cons c w' =>
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hsum
          have hc : k ≤ c := hw c List.mem_cons_self
          have hw' : ∀ x ∈ w', k ≤ x := fun x hx => hw x (List.mem_cons_of_mem c hx)
          refine ⟨c - k, by omega, w', (ih (W - (c - k)) (by omega) w').mpr ⟨hw', by omega⟩, ?_⟩
          congr 1
          omega

private def lowerLevelList (k L : ℕ) : List (List ℕ × ℕ) :=
  (List.range (L + 1)).flatMap fun W =>
    (wordsOfWeight k W).map fun w => (w, k + (L - W))

private lemma lowerLevelList_nonempty (k L : ℕ) : 0 < (lowerLevelList k L).length := by
  have hmem : ([], k + L) ∈ lowerLevelList k L := by
    simp only [lowerLevelList, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨0, by omega, [], (mem_wordsOfWeight k 0 []).mpr ⟨by simp, by simp⟩, by simp⟩
  exact List.length_pos_of_mem hmem

private def nthLower (k L idx : ℕ) : List ℕ × ℕ :=
  let cur := lowerLevelList k L
  if h : idx < cur.length then cur[idx]
  else
    have hcur := lowerLevelList_nonempty k L
    have hidx_pos : 0 < idx := lt_of_lt_of_le hcur (Nat.not_lt.mp h)
    have : idx - cur.length < idx := Nat.sub_lt hidx_pos hcur
    nthLower k (L + 1) (idx - cur.length)
termination_by idx

private noncomputable def pairWeight (k : ℕ) (p : List ℕ × ℕ) : ℕ :=
  p.1.length + (p.1.map (· - k)).sum + (p.2 - k)

private lemma nthLower_prop (k L idx : ℕ) :
    let p := nthLower k L idx
    L ≤ pairWeight k p ∧ (∀ c ∈ p.1, k ≤ c) ∧ k ≤ p.2 := by
  induction idx using Nat.strong_induction_on generalizing L with
  | h idx ih =>
    unfold nthLower
    dsimp only
    split_ifs with hlt
    · have hmem : (lowerLevelList k L)[idx] ∈ lowerLevelList k L := List.getElem_mem hlt
      simp only [lowerLevelList, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨W, hW, w, hw, heq⟩
      change (w, k + (L - W)) = (lowerLevelList k L)[idx] at heq
      obtain ⟨hw_ge, hsum⟩ := (mem_wordsOfWeight k W w).mp hw
      rw [← heq]
      refine ⟨?_, hw_ge, by omega⟩
      dsimp [pairWeight]
      omega
    · have hlen := lowerLevelList_nonempty k L
      have hidx_pos : 0 < idx := lt_of_lt_of_le hlen (Nat.not_lt.mp hlt)
      have hsub : idx - (lowerLevelList k L).length < idx := Nat.sub_lt hidx_pos hlen
      have res := ih (idx - (lowerLevelList k L).length) hsub (L + 1)
      exact ⟨by omega, res.2.1, res.2.2⟩

private lemma nthLower_level_eq (k L idx : ℕ) (hlt : idx < (lowerLevelList k L).length) :
    pairWeight k (lowerLevelList k L)[idx] = L := by
  have hmem : (lowerLevelList k L)[idx] ∈ lowerLevelList k L := List.getElem_mem hlt
  simp only [lowerLevelList, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  rcases hmem with ⟨W, hW, w, hw, heq⟩
  change (w, k + (L - W)) = (lowerLevelList k L)[idx] at heq
  obtain ⟨_, hsum⟩ := (mem_wordsOfWeight k W w).mp hw
  rw [← heq]
  dsimp [pairWeight]
  omega

private lemma nthLower_mem (k : ℕ) (w : List ℕ) (hw : ∀ c ∈ w, k ≤ c) (d : ℕ) (hd : k ≤ d) :
    ∃ n : ℕ, nthLower k 0 n = (w, d) := by
  let W := w.length + (w.map (· - k)).sum
  let L := W + (d - k)
  have hmem : (w, d) ∈ lowerLevelList k L := by
    simp only [lowerLevelList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨W, by omega, w, (mem_wordsOfWeight k W w).mpr ⟨hw, rfl⟩, ?_⟩
    congr 1
    omega
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
  have hfind : ∀ (diff L0 idx : ℕ) (hidx : idx < (lowerLevelList k (L0 + diff)).length),
      ∃ n : ℕ, nthLower k L0 n = (lowerLevelList k (L0 + diff))[idx] := by
    intro diff
    induction diff with
    | zero =>
      intro L0 idx hidx
      refine ⟨idx, ?_⟩
      unfold nthLower
      have hidx' : idx < (lowerLevelList k L0).length := by simpa using hidx
      simp [hidx']
    | succ diff ih =>
      intro L0 idx hidx
      have hidx' : idx < (lowerLevelList k ((L0 + 1) + diff)).length := by
        simpa [Nat.add_assoc, Nat.add_comm 1 diff] using hidx
      obtain ⟨n', hn'⟩ := ih (L0 + 1) idx hidx'
      refine ⟨(lowerLevelList k L0).length + n', ?_⟩
      unfold nthLower
      have hnot : ¬ ((lowerLevelList k L0).length + n' < (lowerLevelList k L0).length) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      simpa [Nat.add_assoc, Nat.add_comm 1 diff] using hn'
  obtain ⟨n, hn⟩ := hfind L 0 idx (by simpa using hidx_lt)
  exact ⟨n, by simpa using hn.trans (by simpa using hidx_eq)⟩

private lemma nthLower_weight_mono (k L i j : ℕ) (hij : i ≤ j) :
    pairWeight k (nthLower k L i) ≤ pairWeight k (nthLower k L j) := by
  induction i using Nat.strong_induction_on generalizing L j with
  | h i ih =>
    unfold nthLower
    dsimp only
    split_ifs with hi hj
    · rw [nthLower_level_eq k L i hi, nthLower_level_eq k L j hj]
    · rw [nthLower_level_eq k L i hi]
      exact (nthLower_prop k (L + 1) (j - (lowerLevelList k L).length)).1.trans' (by omega)
    · exfalso; omega
    · have hlen := lowerLevelList_nonempty k L
      have hidx_pos : 0 < i := lt_of_lt_of_le hlen (Nat.not_lt.mp hi)
      have hsub : i - (lowerLevelList k L).length < i := Nat.sub_lt hidx_pos hlen
      exact ih (i - (lowerLevelList k L).length) hsub (L + 1) (j - (lowerLevelList k L).length) (Nat.sub_le_sub_right hij _)

private lemma branch_gap_disjoint_lower (k : ℕ) (hk : 3 ≤ k) (d₁ c : ℕ)
    (hd₁ : k ≤ d₁) (hc : k ≤ c) :
    Disjoint (Set.Ioo (lurothBranch' (d₁ + 1) (diameter k)) (1 / (d₁ : ℝ)))
             (Set.Icc (1 / (c : ℝ)) (lurothBranch' c (diameter k))) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam := diameter_pos_and_lt_one k hk
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  by_cases hle : c ≤ d₁
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hc_le : (c : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hle
    have hinv : 1 / (d₁ : ℝ) ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc_pos hc_le
    linarith [hx₁.2, hx₂.1]
  · have hge : d₁ + 1 ≤ c := by omega
    have hd11_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d₁ + 1)
    have hc_ge : ((d₁ + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hge
    have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
    have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
    have hd1_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ d₁ + 1)]
    have hinv1 : 1 / (c : ℝ) ≤ 1 / ((d₁ + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hd11_pos hc_ge
    have hinv2 : ((c : ℝ) * ((c : ℝ) - 1))⁻¹ ≤ (((d₁ + 1 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) - 1))⁻¹ :=
      inv_anti₀ (mul_pos hd11_pos hd1_pos) (mul_le_mul hc_ge (by linarith) hd1_pos.le hc_pos.le)
    have hbr_le : lurothBranch' c (diameter k) ≤ lurothBranch' (d₁ + 1) (diameter k) := by
      unfold lurothBranch'
      have hmul := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
      linarith
    linarith [hx₁.1, hx₂.2]

private lemma branch_Ioo_disjoint_lower (k : ℕ) (hk : 3 ≤ k) (c₁ c₂ : ℕ)
    (hc₁ : k ≤ c₁) (hc₂ : k ≤ c₂) (hne : c₁ ≠ c₂) :
    Disjoint (Set.Ioo (1 / (c₁ : ℝ)) (lurothBranch' c₁ (diameter k)))
             (Set.Icc (1 / (c₂ : ℝ)) (lurothBranch' c₂ (diameter k))) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam := diameter_pos_and_lt_one k hk
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc2_ge : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast hlt
    have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
    have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
    have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by linarith
    have hc21_pos : (0 : ℝ) < (c₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₂)]
    have h1 : lurothBranch' c₂ (diameter k) < 1 / (c₁ : ℝ) := by
      unfold lurothBranch'
      have hinv1 : 1 / (c₂ : ℝ) ≤ 1 / ((c₁ : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) hc2_ge
      have hinv2 : ((c₂ : ℝ) * ((c₂ : ℝ) - 1))⁻¹ ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (by linarith) hc1_pos) (mul_le_mul hc2_ge (by linarith) hc1_pos.le hc2_pos.le)
      have hmul : ((c₂ : ℝ) * ((c₂ : ℝ) - 1))⁻¹ * diameter k < (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 := by
        calc ((c₂ : ℝ) * ((c₂ : ℝ) - 1))⁻¹ * diameter k
            ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * diameter k := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
          _ < (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 := mul_lt_mul_of_pos_left hdiam.2 (inv_pos.mpr (mul_pos (by linarith) hc1_pos))
      have heq : 1 / ((c₁ : ℝ) + 1) + (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 = 1 / (c₁ : ℝ) := by
        have hne1 : (c₁ : ℝ) ≠ 0 := hc1_pos.ne'
        have hne2 : (c₁ : ℝ) + 1 ≠ 0 := by linarith
        field_simp
      linarith
    linarith [hx₁.1, hx₂.2]
  · have hc1_ge : (c₂ : ℝ) + 1 ≤ (c₁ : ℝ) := by exact_mod_cast hgt
    have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
    have hc21_pos : (0 : ℝ) < (c₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₂)]
    have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by linarith
    have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
    have h1 : lurothBranch' c₁ (diameter k) < 1 / (c₂ : ℝ) := by
      unfold lurothBranch'
      have hinv1 : 1 / (c₁ : ℝ) ≤ 1 / ((c₂ : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) hc1_ge
      have hinv2 : ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ ≤ (((c₂ : ℝ) + 1) * (c₂ : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (by linarith) hc2_pos) (mul_le_mul hc1_ge (by linarith) hc2_pos.le hc1_pos.le)
      have hmul : ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * diameter k < (((c₂ : ℝ) + 1) * (c₂ : ℝ))⁻¹ * 1 := by
        calc ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * diameter k
            ≤ (((c₂ : ℝ) + 1) * (c₂ : ℝ))⁻¹ * diameter k := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
          _ < (((c₂ : ℝ) + 1) * (c₂ : ℝ))⁻¹ * 1 := mul_lt_mul_of_pos_left hdiam.2 (inv_pos.mpr (mul_pos (by linarith) hc2_pos))
      have heq : 1 / ((c₂ : ℝ) + 1) + (((c₂ : ℝ) + 1) * (c₂ : ℝ))⁻¹ * 1 = 1 / (c₂ : ℝ) := by
        have hne1 : (c₂ : ℝ) ≠ 0 := hc2_pos.ne'
        have hne2 : (c₂ : ℝ) + 1 ≠ 0 := by linarith
        field_simp
      linarith
    linarith [hx₁.2, hx₂.1]

private lemma avoid_earlier_lower_aux (k : ℕ) (hk : 3 ≤ k) (w₁ w₂ : List ℕ)
    (hw₁ : ∀ c ∈ w₁, k ≤ c) (hw₂ : ∀ c ∈ w₂, k ≤ c)
    (d₁ d₂ : ℕ) (hd₁ : k ≤ d₁) (hd₂ : k ≤ d₂)
    (hwt : pairWeight k (w₁, d₁) ≤ pairWeight k (w₂, d₂))
    (S : Set ℝ) (hS : S ⊆ Set.Icc 0 (lurothBranch' (d₂ + 1) (diameter k)) ∨ S ⊆ Set.Icc (1 / (d₂ : ℝ)) (lurothBranch' d₂ (diameter k))) :
    Disjoint (Set.Ioo (lurothWord' w₁ (lurothBranch' (d₁ + 1) (diameter k))) (lurothWord' w₁ (1 / (d₁ : ℝ))))
             (lurothWord' w₂ '' S) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam := diameter_pos_and_lt_one k hk
  have hS_icc : S ⊆ Set.Icc 0 (diameter k) := by
    rcases hS with hS | hS
    · intro t ht
      have h := hS ht
      have hhi := (lurothBranch'_maps_Icc_lower k hk (d₂ + 1) (by omega) ⟨hdiam.1.le, le_rfl⟩).2
      exact ⟨h.1, le_trans h.2 hhi⟩
    · intro t ht
      have h := hS ht
      have hlo : (0 : ℝ) ≤ 1 / (d₂ : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg d₂)
      have hhi := (lurothBranch'_maps_Icc_lower k hk d₂ hd₂ ⟨hdiam.1.le, le_rfl⟩).2
      exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩
  induction w₁ generalizing w₂ with
  | nil =>
    simp only [lurothWord', List.foldr_nil]
    cases w₂ with
    | nil =>
      have hS_eq : lurothWord' [] '' S = S := by ext; simp [lurothWord']
      rw [hS_eq]
      have hd_le : d₁ ≤ d₂ := by dsimp [pairWeight] at hwt; simp at hwt; omega
      rcases eq_or_lt_of_le hd_le with rfl | hlt
      · rcases hS with hS | hS
        · rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.1, (hS hx₂).2]
        · rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.2, (hS hx₂).1]
      · have hd1_ge : d₁ + 1 ≤ d₂ := hlt
        have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
        have hsub : S ⊆ Set.Iic (lurothBranch' (d₁ + 1) (diameter k)) := by
          rcases hS with hS | hS
          · intro t ht
            have h := (hS ht).2
            have hd11_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d₁ + 1)
            have hd11_ge2 : (2 : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d₁ + 1)
            have hd11_1_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) - 1 := by linarith
            have hd21_pos : (0 : ℝ) < ((d₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d₂ + 1)
            have hle_d : ((d₁ + 1 : ℕ) : ℝ) ≤ ((d₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d₁ + 1 ≤ d₂ + 1)
            have hinv1 : 1 / ((d₂ + 1 : ℕ) : ℝ) ≤ 1 / ((d₁ + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hd11_pos hle_d
            have hinv2 : (((d₂ + 1 : ℕ) : ℝ) * (((d₂ + 1 : ℕ) : ℝ) - 1))⁻¹ ≤
                (((d₁ + 1 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) - 1))⁻¹ :=
              inv_anti₀ (mul_pos hd11_pos hd11_1_pos) (mul_le_mul hle_d (by linarith) hd11_1_pos.le hd21_pos.le)
            have hbr : lurothBranch' (d₂ + 1) (diameter k) ≤ lurothBranch' (d₁ + 1) (diameter k) := by
              unfold lurothBranch'; linarith [mul_le_mul_of_nonneg_right hinv2 hdiam.1.le]
            exact le_trans h hbr
          · intro t ht
            have h := (hS ht).2
            have hlt_br : lurothBranch' d₂ (diameter k) ≤ lurothBranch' (d₁ + 1) (diameter k) := by
              have hd2_ge : ((d₁ + 1 : ℕ) : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd1_ge
              have hd11_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d₁ + 1)
              have hd11_ge2 : (2 : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d₁ + 1)
              have hd11_1_pos : (0 : ℝ) < ((d₁ + 1 : ℕ) : ℝ) - 1 := by linarith
              have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by linarith
              have hinv1 : 1 / (d₂ : ℝ) ≤ 1 / ((d₁ + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hd11_pos hd2_ge
              have hinv2 : ((d₂ : ℝ) * ((d₂ : ℝ) - 1))⁻¹ ≤ (((d₁ + 1 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) - 1))⁻¹ :=
                inv_anti₀ (mul_pos hd11_pos hd11_1_pos) (mul_le_mul hd2_ge (by linarith) hd11_1_pos.le hd2_pos.le)
              unfold lurothBranch'; linarith [mul_le_mul_of_nonneg_right hinv2 hdiam.1.le]
            exact le_trans h hlt_br
        rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hle : x ≤ lurothBranch' (d₁ + 1) (diameter k) := hsub hx₂
        linarith [hx₁.1]
    | cons c w₂' =>
      have hc := hw₂ c List.mem_cons_self
      have hw₂' : ∀ x ∈ w₂', k ≤ x := fun x hx => hw₂ x (List.mem_cons_of_mem c hx)
      have himg : lurothWord' (c :: w₂') '' S ⊆ Set.Icc (1 / (c : ℝ)) (lurothBranch' c (diameter k)) := by
        rintro x ⟨z, hz, rfl⟩
        have hz' := lurothWord'_maps_Icc_lower k hk w₂' hw₂' (hS_icc hz)
        change lurothBranch' c (lurothWord' w₂' z) ∈ _
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
        have hsc_pos : (0 : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc_pos hc1_pos).le
        unfold lurothBranch'
        exact ⟨by linarith [mul_le_mul_of_nonneg_left hz'.1 hsc_pos],
               by linarith [mul_le_mul_of_nonneg_left hz'.2 hsc_pos]⟩
      exact (branch_gap_disjoint_lower k hk d₁ c hd₁ hc).mono_right himg
  | cons c₁ w₁' ih =>
    cases w₂ with
    | nil =>
      have hc₁ := hw₁ c₁ List.mem_cons_self
      have hw₁' : ∀ x ∈ w₁', k ≤ x := fun x hx => hw₁ x (List.mem_cons_of_mem c₁ hx)
      have hwt_lt : c₁ + 1 ≤ d₂ := by
        dsimp [pairWeight] at hwt
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_nil, List.map_nil, List.sum_nil] at hwt
        omega
      have hS_eq : lurothWord' [] '' S = S := by ext; simp [lurothWord']
      rw [hS_eq]
      have hleft : Set.Ioo (lurothWord' (c₁ :: w₁') (lurothBranch' (d₁ + 1) (diameter k)))
          (lurothWord' (c₁ :: w₁') (1 / (d₁ : ℝ))) ⊆ Set.Ioo (1 / (c₁ : ℝ)) (lurothBranch' c₁ (diameter k)) := by
        intro x hx
        have h1d : lurothBranch' (d₁ + 1) (diameter k) ∈ Set.Icc 0 (diameter k) :=
          lurothBranch'_maps_Icc_lower k hk (d₁ + 1) (by omega) ⟨hdiam.1.le, le_rfl⟩
        have h2d : 1 / (d₁ : ℝ) ∈ Set.Icc 0 (diameter k) := by
          have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
          have h1 : 1 / (d₁ : ℝ) = lurothBranch' d₁ 0 := by unfold lurothBranch'; ring
          rw [h1]
          exact lurothBranch'_maps_Icc_lower k hk d₁ hd₁ ⟨le_rfl, hdiam.1.le⟩
        have hw1a := lurothWord'_maps_Icc_lower k hk w₁' hw₁' h1d
        have hw1b := lurothWord'_maps_Icc_lower k hk w₁' hw₁' h2d
        have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
        have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
        have hsc_pos : (0 : ℝ) ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc1_pos hc11_pos).le
        change lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))) < x ∧
          x < lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) at hx
        have hl : 1 / (c₁ : ℝ) ≤ lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))) := by
          set a := lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))
          have hmul : 0 ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * a := mul_nonneg hsc_pos hw1a.1
          unfold lurothBranch'; linarith
        have hr : lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) ≤ lurothBranch' c₁ (diameter k) := by
          have hmul := mul_le_mul_of_nonneg_left hw1b.2 hsc_pos
          unfold lurothBranch'; linarith
        exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩
      have hright : S ⊆ Set.Iic (1 / (c₁ : ℝ)) := by
        have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
        have hc1_ge : (c₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hwt_lt
        have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by linarith
        have hd21_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ d₂)]
        have hbr_le : lurothBranch' d₂ (diameter k) ≤ 1 / (c₁ : ℝ) := by
          unfold lurothBranch'
          have hinv1 : 1 / (d₂ : ℝ) ≤ 1 / ((c₁ : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) hc1_ge
          have hinv2 : ((d₂ : ℝ) * ((d₂ : ℝ) - 1))⁻¹ ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ :=
            inv_anti₀ (mul_pos (by linarith) hc1_pos) (mul_le_mul hc1_ge (by linarith) hc1_pos.le hd2_pos.le)
          have hmul : ((d₂ : ℝ) * ((d₂ : ℝ) - 1))⁻¹ * diameter k ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 := by
            calc ((d₂ : ℝ) * ((d₂ : ℝ) - 1))⁻¹ * diameter k
                ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * diameter k := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
              _ ≤ (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hdiam.2.le (inv_nonneg.mpr (mul_pos (by linarith) hc1_pos).le)
          have heq : 1 / ((c₁ : ℝ) + 1) + (((c₁ : ℝ) + 1) * (c₁ : ℝ))⁻¹ * 1 = 1 / (c₁ : ℝ) := by
            have hne1 : (c₁ : ℝ) ≠ 0 := hc1_pos.ne'
            have hne2 : (c₁ : ℝ) + 1 ≠ 0 := by linarith
            field_simp
          linarith
        rcases hS with hS | hS
        · intro t ht
          have h := (hS ht).2
          have hle_d2 : lurothBranch' (d₂ + 1) (diameter k) ≤ lurothBranch' d₂ (diameter k) := by
            have hd2_le : (d₂ : ℝ) ≤ ((d₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d₂ ≤ d₂ + 1)
            have hd21_pos' : (0 : ℝ) < ((d₂ + 1 : ℕ) : ℝ) := by linarith
            have hinv1 : 1 / ((d₂ + 1 : ℕ) : ℝ) ≤ 1 / (d₂ : ℝ) := one_div_le_one_div_of_le hd2_pos hd2_le
            have hinv2 : (((d₂ + 1 : ℕ) : ℝ) * (((d₂ + 1 : ℕ) : ℝ) - 1))⁻¹ ≤ ((d₂ : ℝ) * ((d₂ : ℝ) - 1))⁻¹ :=
              inv_anti₀ (mul_pos hd2_pos hd21_pos) (mul_le_mul hd2_le (by linarith) hd21_pos.le hd21_pos'.le)
            unfold lurothBranch'; linarith [mul_le_mul_of_nonneg_right hinv2 hdiam.1.le]
          exact le_trans h (le_trans hle_d2 hbr_le)
        · intro t ht; exact le_trans (hS ht).2 hbr_le
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      have h1 := (hleft hx₁).1
      have h2 : x ≤ 1 / (c₁ : ℝ) := hright hx₂
      linarith
    | cons c₂ w₂' =>
      have hc₁ := hw₁ c₁ List.mem_cons_self
      have hc₂ := hw₂ c₂ List.mem_cons_self
      have hw₁' : ∀ x ∈ w₁', k ≤ x := fun x hx => hw₁ x (List.mem_cons_of_mem c₁ hx)
      have hw₂' : ∀ x ∈ w₂', k ≤ x := fun x hx => hw₂ x (List.mem_cons_of_mem c₂ hx)
      by_cases heq : c₁ = c₂
      · subst heq
        have hwt' : pairWeight k (w₁', d₁) ≤ pairWeight k (w₂', d₂) := by
          dsimp [pairWeight] at hwt ⊢
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hwt
          omega
        have hih := ih w₂' hw₁' hw₂' hwt'
        have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
        have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
        have hbr_strict : StrictMono (lurothBranch' c₁) := by
          intro a b hab
          unfold lurothBranch'
          have : 0 < ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ := inv_pos.mpr (mul_pos hc1_pos hc11_pos)
          nlinarith
        rw [Set.disjoint_left]
        rintro x hx ⟨z, hz, hzx⟩
        change lurothBranch' c₁ (lurothWord' w₂' z) = x at hzx
        rw [← hzx] at hx
        change lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))) < lurothBranch' c₁ (lurothWord' w₂' z) ∧
          lurothBranch' c₁ (lurothWord' w₂' z) < lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) at hx
        exact Set.disjoint_left.mp hih ⟨hbr_strict.lt_iff_lt.mp hx.1, hbr_strict.lt_iff_lt.mp hx.2⟩ ⟨z, hz, rfl⟩
      · have hdisj := branch_Ioo_disjoint_lower k hk c₁ c₂ hc₁ hc₂ heq
        have hleft : Set.Ioo (lurothWord' (c₁ :: w₁') (lurothBranch' (d₁ + 1) (diameter k)))
            (lurothWord' (c₁ :: w₁') (1 / (d₁ : ℝ))) ⊆ Set.Ioo (1 / (c₁ : ℝ)) (lurothBranch' c₁ (diameter k)) := by
          intro x hx
          have h1d : lurothBranch' (d₁ + 1) (diameter k) ∈ Set.Icc 0 (diameter k) :=
            lurothBranch'_maps_Icc_lower k hk (d₁ + 1) (by omega) ⟨hdiam.1.le, le_rfl⟩
          have h2d : 1 / (d₁ : ℝ) ∈ Set.Icc 0 (diameter k) := by
            have h1 : 1 / (d₁ : ℝ) = lurothBranch' d₁ 0 := by unfold lurothBranch'; ring
            rw [h1]
            exact lurothBranch'_maps_Icc_lower k hk d₁ hd₁ ⟨le_rfl, hdiam.1.le⟩
          have hw1a := lurothWord'_maps_Icc_lower k hk w₁' hw₁' h1d
          have hw1b := lurothWord'_maps_Icc_lower k hk w₁' hw₁' h2d
          have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
          have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
          have hsc_pos : (0 : ℝ) ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc1_pos hc11_pos).le
          change lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))) < x ∧
            x < lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) at hx
          have hl : 1 / (c₁ : ℝ) ≤ lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))) := by
            set a := lurothWord' w₁' (lurothBranch' (d₁ + 1) (diameter k))
            have hmul : 0 ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * a := mul_nonneg hsc_pos hw1a.1
            unfold lurothBranch'; linarith
          have hr : lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) ≤ lurothBranch' c₁ (diameter k) := by
            have hmul := mul_le_mul_of_nonneg_left hw1b.2 hsc_pos
            unfold lurothBranch'; linarith
          exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩
        have hright : lurothWord' (c₂ :: w₂') '' S ⊆
            Set.Icc (1 / (c₂ : ℝ)) (lurothBranch' c₂ (diameter k)) := by
          rintro x ⟨z, hz, rfl⟩
          have hz' := lurothWord'_maps_Icc_lower k hk w₂' hw₂' (hS_icc hz)
          change lurothBranch' c₂ (lurothWord' w₂' z) ∈ _
          have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
          have hc21_pos : (0 : ℝ) < (c₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₂)]
          have hsc_pos : (0 : ℝ) ≤ ((c₂ : ℝ) * ((c₂ : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc2_pos hc21_pos).le
          unfold lurothBranch'
          exact ⟨by linarith [mul_le_mul_of_nonneg_left hz'.1 hsc_pos],
                 by linarith [mul_le_mul_of_nonneg_left hz'.2 hsc_pos]⟩
        exact (hdisj.mono_left hleft).mono_right hright

private lemma gap_disjoint_closure_lower (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ c ∈ w, k ≤ c)
    (d : ℕ) (hd : k ≤ d) :
    Disjoint (Set.Ioo (lurothWord' w (lurothBranch' (d + 1) (diameter k))) (lurothWord' w (1 / (d : ℝ))))
             (closure (lowerDigitSet k)) := by
  have hdiam := diameter_pos_and_lt_one k hk
  have hdisj_lower : Disjoint (Set.Ioo (lurothWord' w (lurothBranch' (d + 1) (diameter k))) (lurothWord' w (1 / (d : ℝ))))
      (lowerDigitSet k) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨seq, hseq, rfl⟩
    induction w generalizing seq with
    | nil =>
      simp only [lurothWord', List.foldr_nil] at hx
      have hsucc := lurothValue_succ seq (fun i => by have := hseq i; omega)
      have htail_mem : lurothValue (fun i => seq (i + 1)) ∈ lowerDigitSet k :=
        ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
      have htail_icc := subset_closure htail_mem
      have htail_hull := closure_lowerDigitSet_subset_Icc k (by omega) htail_icc
      rw [hsucc] at hx
      by_cases hle : seq 0 ≤ d
      · have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by exact_mod_cast (by have := hseq 0; omega : 0 < seq 0)
        have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by have := hseq 0; omega : 2 ≤ seq 0)]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hs0_le : (seq 0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
        have h1 : 1 / (d : ℝ) ≤ 1 / (seq 0 : ℝ) := one_div_le_one_div_of_le hs0_pos hs0_le
        have h2 : 1 / (seq 0 : ℝ) ≤ lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) := by
          unfold lurothBranch'
          linarith [mul_nonneg (inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le) htail_hull.1]
        linarith [hx.2]
      · have hge : d + 1 ≤ seq 0 := by omega
        have hd11_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1)
        have hd11_1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ d + 1)]
        have hs0_ge : ((d + 1 : ℕ) : ℝ) ≤ (seq 0 : ℝ) := by exact_mod_cast hge
        have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by linarith
        have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by have := hseq 0; omega : 2 ≤ seq 0)]
        have hinv1 : 1 / (seq 0 : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hd11_pos hs0_ge
        have hinv2 : ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ ≤ (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1))⁻¹ :=
          inv_anti₀ (mul_pos hd11_pos hd11_1_pos) (mul_le_mul hs0_ge (by linarith) hd11_1_pos.le hs0_pos.le)
        have hbr : lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) ≤ lurothBranch' (d + 1) (diameter k) := by
          unfold lurothBranch'
          have h1 := mul_le_mul_of_nonneg_left htail_hull.2 (inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le)
          have h2 := mul_le_mul_of_nonneg_right hinv2 hdiam.1.le
          linarith
        linarith [hx.1]
    | cons c w' ih =>
      have hc := hw c List.mem_cons_self
      have hw' : ∀ x ∈ w', k ≤ x := fun x hx => hw x (List.mem_cons_of_mem c hx)
      have hsucc := lurothValue_succ seq (fun i => by have := hseq i; omega)
      have htail_mem : lurothValue (fun i => seq (i + 1)) ∈ lowerDigitSet k :=
        ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
      have htail_hull := closure_lowerDigitSet_subset_Icc k (by omega) (subset_closure htail_mem)
      by_cases heq : seq 0 = c
      · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
        have hbr_strict : StrictMono (lurothBranch' c) := by
          intro a b hab
          unfold lurothBranch'
          have : 0 < ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_pos.mpr (mul_pos hc_pos hc1_pos)
          nlinarith
        rw [hsucc, heq] at hx
        change lurothBranch' c (lurothWord' w' (lurothBranch' (d + 1) (diameter k))) < lurothBranch' c (lurothValue (fun i => seq (i + 1))) ∧
          lurothBranch' c (lurothValue (fun i => seq (i + 1))) < lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) at hx
        exact ih hw' (fun i => seq (i + 1)) (fun i => hseq (i + 1)) ⟨hbr_strict.lt_iff_lt.mp hx.1, hbr_strict.lt_iff_lt.mp hx.2⟩
      · have hdisj := branch_Ioo_disjoint_lower k hk c (seq 0) hc (hseq 0).2 (Ne.symm heq)
        have hleft : lurothValue seq ∈ Set.Ioo (1 / (c : ℝ)) (lurothBranch' c (diameter k)) := by
          have h1d : lurothBranch' (d + 1) (diameter k) ∈ Set.Icc 0 (diameter k) :=
            lurothBranch'_maps_Icc_lower k hk (d + 1) (by omega) ⟨hdiam.1.le, le_rfl⟩
          have h2d : 1 / (d : ℝ) ∈ Set.Icc 0 (diameter k) := by
            have h1 : 1 / (d : ℝ) = lurothBranch' d 0 := by unfold lurothBranch'; ring
            rw [h1]
            exact lurothBranch'_maps_Icc_lower k hk d hd ⟨le_rfl, hdiam.1.le⟩
          have hw1a := lurothWord'_maps_Icc_lower k hk w' hw' h1d
          have hw1b := lurothWord'_maps_Icc_lower k hk w' hw' h2d
          have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
          have hsc_pos : (0 : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc_pos hc1_pos).le
          change lurothBranch' c (lurothWord' w' (lurothBranch' (d + 1) (diameter k))) < lurothValue seq ∧
            lurothValue seq < lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) at hx
          have hl : 1 / (c : ℝ) ≤ lurothBranch' c (lurothWord' w' (lurothBranch' (d + 1) (diameter k))) := by
            set a := lurothWord' w' (lurothBranch' (d + 1) (diameter k))
            have hmul : 0 ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * a := mul_nonneg hsc_pos hw1a.1
            unfold lurothBranch'; linarith
          have hr : lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) ≤ lurothBranch' c (diameter k) := by
            have hmul := mul_le_mul_of_nonneg_left hw1b.2 hsc_pos
            unfold lurothBranch'; linarith
          exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩
        have hright : lurothValue seq ∈ Set.Icc (1 / (seq 0 : ℝ)) (lurothBranch' (seq 0) (diameter k)) := by
          rw [hsucc]
          have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by exact_mod_cast (by have := hseq 0; omega : 0 < seq 0)
          have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by have := hseq 0; omega : 2 ≤ seq 0)]
          have hsc_pos : (0 : ℝ) ≤ ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le
          unfold lurothBranch'
          exact ⟨by linarith [mul_le_mul_of_nonneg_left htail_hull.1 hsc_pos],
                 by linarith [mul_le_mul_of_nonneg_left htail_hull.2 hsc_pos]⟩
        exact Set.disjoint_left.mp hdisj hleft hright
  exact hdisj_lower.closure_right isOpen_Ioo

private lemma Icc_partition_lower' (k : ℕ) (hk : 3 ≤ k) {z : ℝ} (hz : z ∈ Set.Icc 0 (diameter k)) (hz_pos : 0 < z) :
    (∃ d, k ≤ d ∧ z ∈ Set.Icc (1 / (d : ℝ)) (lurothBranch' d (diameter k))) ∨
    (∃ d, k ≤ d ∧ z ∈ Set.Ioo (lurothBranch' (d + 1) (diameter k)) (1 / (d : ℝ))) := by
  by_contra hnot
  push_neg at hnot
  have hlt_all : ∀ n : ℕ, z < 1 / ((k + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have hk_mem := hnot.1 k le_rfl
      rw [Set.mem_Icc, not_and] at hk_mem
      by_contra hge
      push_neg at hge
      have hle : z ≤ lurothBranch' k (diameter k) := by
        rw [lurothBranch'_k_diam k (by omega)]
        exact hz.2
      exact hk_mem hge hle
    | succ n ih =>
      have hgap := hnot.2 (k + n) (by omega)
      rw [Set.mem_Ioo, not_and] at hgap
      have hle_br : z ≤ lurothBranch' (k + n + 1) (diameter k) := by
        by_contra hgt
        push_neg at hgt
        exact hgap hgt ih
      have hmem := hnot.1 (k + n + 1) (by omega)
      rw [Set.mem_Icc, not_and] at hmem
      by_contra hge
      push_neg at hge
      exact hmem hge hle_br
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hz_pos
  have h1 := hlt_all (N + 1)
  have h2 : 1 / ((k + (N + 1) : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : 0 < N + 1)
    have hle : (N : ℝ) + 1 ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k + (N + 1))
    exact one_div_le_one_div_of_le hN1_pos hle
  linarith

private lemma gap_eq_lower (d diam : ℝ) (hd0 : d ≠ 0) (hd1 : d + 1 ≠ 0) :
    1 / d - (1 / (d + 1) + ((d + 1) * (d + 1 - 1))⁻¹ * diam) = (1 - diam) / (d * (d + 1)) := by
  rw [show d + 1 - 1 = d by ring, eq_div_iff (mul_ne_zero hd0 hd1)]
  calc (1 / d - (1 / (d + 1) + ((d + 1) * d)⁻¹ * diam)) * (d * (d + 1))
      = (d * d⁻¹) * (d + 1) - ((d + 1) * (d + 1)⁻¹) * d - (((d + 1) * d) * ((d + 1) * d)⁻¹) * diam := by ring
    _ = 1 * (d + 1) - 1 * d - 1 * diam := by rw [mul_inv_cancel₀ hd0, mul_inv_cancel₀ hd1, mul_inv_cancel₀ (mul_ne_zero hd1 hd0)]
    _ = 1 - diam := by ring

private lemma lb_eq_lower (d diam : ℝ) (hd0 : d ≠ 0) (hd1 : d + 1 ≠ 0) :
    1 / (d + 1) + ((d + 1) * (d + 1 - 1))⁻¹ * diam = (d + diam) / (d * (d + 1)) := by
  rw [show d + 1 - 1 = d by ring, eq_div_iff (mul_ne_zero hd0 hd1)]
  calc (1 / (d + 1) + ((d + 1) * d)⁻¹ * diam) * (d * (d + 1))
      = ((d + 1) * (d + 1)⁻¹) * d + (((d + 1) * d) * ((d + 1) * d)⁻¹) * diam := by ring
    _ = 1 * d + 1 * diam := by rw [mul_inv_cancel₀ hd1, mul_inv_cancel₀ (mul_ne_zero hd1 hd0)]
    _ = d + diam := by ring

private lemma rb_eq_lower (d diam : ℝ) (hd0 : d ≠ 0) (hd_sub1 : d - 1 ≠ 0) :
    1 / d + (d * (d - 1))⁻¹ * diam - 1 / d = diam / (d * (d - 1)) := by
  rw [eq_div_iff (mul_ne_zero hd0 hd_sub1)]
  calc (1 / d + (d * (d - 1))⁻¹ * diam - 1 / d) * (d * (d - 1))
      = ((d * (d - 1)) * (d * (d - 1))⁻¹) * diam := by ring
    _ = 1 * diam := by rw [mul_inv_cancel₀ (mul_ne_zero hd0 hd_sub1)]
    _ = diam := one_mul diam

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ g : GapPresentation (closure (lowerDigitSet k))
      (((k : ℝ) + diameter k) / (1 - diameter k))
      (diameter k / (1 - diameter k)),
      g.lo = 0 ∧ g.hi = diameter k ∧ ∀ n, (g.gaps n).2 - (g.gaps n).1 < 1 - diameter k := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam := diameter_pos_and_lt_one k hk
  have hdiam_pos := hdiam.1
  have hdiam_lt_one := hdiam.2
  let gapPair : ℕ → List ℕ × ℕ := fun n => nthLower k 0 n
  let gfn : ℕ → ℝ × ℝ := fun n =>
    let p := gapPair n
    (lurothWord' p.1 (lurothBranch' (p.2 + 1) (diameter k)), lurothWord' p.1 (1 / (p.2 : ℝ)))
  let lB : ℕ → ℝ := fun n =>
    let p := gapPair n
    wordScale p.1 * lurothBranch' (p.2 + 1) (diameter k)
  let rB : ℕ → ℝ := fun n =>
    let p := gapPair n
    wordScale p.1 * (lurothBranch' p.2 (diameter k) - 1 / (p.2 : ℝ))
  refine ⟨{
    lo := 0
    hi := diameter k
    hull_le := hdiam_pos.le
    subset_hull := closure_lowerDigitSet_subset_Icc k (by omega)
    lo_mem := by simpa [lurothWord'] using lurothWord'_zero_mem_closure_lower k hk [] (by simp)
    hi_mem := subset_closure ⟨fun _ => k, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, (const_m_lurothValue k (by omega)).symm⟩
    gaps := gfn
    gap_lt := fun n => by
      have hp := nthLower_prop k 0 n
      have hd_ge : k ≤ (gapPair n).2 := hp.2.2
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => by have := hp.2.1 c hc; omega)
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) + 1 := by linarith
      dsimp [gfn]
      rw [lurothWord'_affine _ (lurothBranch' ((gapPair n).2 + 1) (diameter k)),
          lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ))]
      have hlt : lurothBranch' ((gapPair n).2 + 1) (diameter k) < 1 / ((gapPair n).2 : ℝ) := by
        unfold lurothBranch'
        push_cast
        have hdiff := gap_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd1_pos.ne'
        have hpos : 0 < (1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)) :=
          div_pos (by linarith) (mul_pos hd_pos hd1_pos)
        linarith
      linarith [mul_lt_mul_of_pos_left hlt hsc.1]
    gap_disjoint := fun n => by
      have hp := nthLower_prop k 0 n
      exact gap_disjoint_closure_lower k hk (gapPair n).1 hp.2.1 (gapPair n).2 hp.2.2
    gap_endpoints := fun n => by
      have hp := nthLower_prop k 0 n
      have hd_ge : k ≤ (gapPair n).2 := hp.2.2
      dsimp [gfn]
      constructor
      · rw [← lurothWord'_append_singleton]
        apply subset_closure
        apply lurothWord'_mem_lower k hk _ (fun c hc => ?_)
          ⟨fun _ => k, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, (const_m_lurothValue k (by omega)).symm⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact hp.2.1 c hc
        · simp at hc; subst hc; omega
      · have h1 : (1 / ((gapPair n).2 : ℝ)) = lurothBranch' (gapPair n).2 0 := by unfold lurothBranch'; ring
        rw [h1, ← lurothWord'_append_singleton]
        apply lurothWord'_zero_mem_closure_lower k hk
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hp.2.1 c hc
        · simp at hc; subst hc; exact hd_ge
    cover_compl := fun x hx hnot_mem => by
      by_contra hnot_gap
      push_neg at hnot_gap
      have hnogap : ∀ w : List ℕ, (∀ c ∈ w, k ≤ c) → ∀ d : ℕ, k ≤ d →
          x ∉ Set.Ioo (lurothWord' w (lurothBranch' (d + 1) (diameter k))) (lurothWord' w (1 / (d : ℝ))) := by
        intro w hw d hd
        obtain ⟨n, hn⟩ := nthLower_mem k w hw d hd
        have h := hnot_gap n
        dsimp [gfn, gapPair] at h
        rw [hn] at h
        exact h
      let P : List ℕ → Prop := fun w =>
        (∀ c ∈ w, k ≤ c) ∧ x ∈ lurothWord' w '' Set.Icc 0 (diameter k)
      have hP0 : P [] := ⟨by simp, ⟨x, hx, by simp [lurothWord']⟩⟩
      have hstep : ∀ w, P w → ∃ c : ℕ, P (w ++ [c]) := by
        intro w ⟨hw, z, hz, hzx⟩
        have hz_pos : 0 < z := by
          rcases eq_or_lt_of_le hz.1 with rfl | hpos
          · exfalso
            rw [← hzx] at hnot_mem
            exact hnot_mem (lurothWord'_zero_mem_closure_lower k hk w hw)
          · exact hpos
        have hpart := Icc_partition_lower' k hk hz hz_pos
        rcases hpart with ⟨c, hc, hzc⟩ | ⟨d, hd, hzd⟩
        · refine ⟨c, fun u hu => ?_, ?_⟩
          · rcases List.mem_append.mp hu with hu | hu
            · exact hw u hu
            · simp at hu; subst hu; exact hc
          · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
            have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
            have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
            have hc1_ne : (c : ℝ) - 1 ≠ 0 := hc1_pos.ne'
            let u : ℝ := (z - 1 / (c : ℝ)) * ((c : ℝ) * ((c : ℝ) - 1))
            have hbu : lurothBranch' c u = z := by
              unfold lurothBranch'; dsimp [u]; field_simp; ring
            have hu_icc : u ∈ Set.Icc 0 (diameter k) := by
              have h1 := hzc.1; have h2 := hzc.2
              unfold lurothBranch' at h2
              have hmul_pos : 0 < (c : ℝ) * ((c : ℝ) - 1) := mul_pos hc_pos hc1_pos
              have ha : 0 ≤ u := mul_nonneg (by linarith) hmul_pos.le
              have hb : u ≤ diameter k := by
                have hsub : z - 1 / (c : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * diameter k := by linarith
                calc (z - 1 / (c : ℝ)) * ((c : ℝ) * ((c : ℝ) - 1))
                    ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * diameter k * ((c : ℝ) * ((c : ℝ) - 1)) :=
                      mul_le_mul_of_nonneg_right hsub hmul_pos.le
                  _ = diameter k := by field_simp
              exact ⟨ha, hb⟩
            exact ⟨u, hu_icc, by rw [lurothWord'_append_singleton, hbu, hzx]⟩
        · exfalso
          have hsc := wordScale_pos_and_le w (fun c hc => by have := hw c hc; omega)
          apply hnogap w hw d hd
          rw [← hzx, lurothWord'_affine w (lurothBranch' (d + 1) (diameter k)),
              lurothWord'_affine w z, lurothWord'_affine w (1 / (d : ℝ))]
          exact ⟨by linarith [mul_lt_mul_of_pos_left hzd.1 hsc.1],
                 by linarith [mul_lt_mul_of_pos_left hzd.2 hsc.1]⟩
      let pref : ∀ n : ℕ, { w : List ℕ // w.length = n ∧ P w } :=
        Nat.rec ⟨[], rfl, hP0⟩ (fun n prev =>
          let c := Classical.choose (hstep prev.val prev.2.2)
          let hc := Classical.choose_spec (hstep prev.val prev.2.2)
          ⟨prev.val ++ [c], by simp [prev.2.1], hc⟩)
      let seq : ℕ → ℕ := fun n => Classical.choose (hstep (pref n).val (pref n).2.2)
      have hpref_succ : ∀ n, (pref (n + 1)).val = (pref n).val ++ [seq n] := fun _ => rfl
      have hseq_prop : ∀ n, k ≤ seq n := by
        intro n
        have hmem : seq n ∈ (pref (n + 1)).val := by
          rw [hpref_succ]; exact List.mem_append_right _ List.mem_cons_self
        exact (pref (n + 1)).2.2.1 (seq n) hmem
      have hscale_eq : ∀ n, wordScale (pref n).val =
          (∏ j ∈ Finset.range n, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹ := by
        intro n
        induction n with
        | zero => simp [pref, wordScale_nil]
        | succ n ih => rw [hpref_succ, wordScale_append_singleton, ih, Finset.prod_range_succ, ← mul_inv]
      let term : ℕ → ℝ := fun i =>
        ((seq i : ℝ) * ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹
      have hword_eq : ∀ n, lurothWord' (pref n).val 0 = ∑ i ∈ Finset.range n, term i := by
        intro n
        induction n with
        | zero => simp [pref, lurothWord']
        | succ n ih =>
          rw [hpref_succ, lurothWord'_append_singleton, lurothWord'_affine, ih, Finset.sum_range_succ]
          unfold lurothBranch'
          rw [hscale_eq n]
          simp [term]
      have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by exact_mod_cast (by have := hseq_prop i; omega : 2 ≤ seq i)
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
        · have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by rw [mul_inv, inv_pow]
          rw [hpow_eq]
          exact inv_anti₀ (by positivity) (mul_le_mul (h2_le i) (hprod_ge i) (by positivity) (by linarith [h2_le i]))
      have htend_val : Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds (lurothValue seq)) := by
        change Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds (∑' i, term i))
        simpa [hword_eq] using hsum.hasSum.tendsto_sum_nat
      have htend_x : Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds x) := by
        have hdist_le : ∀ n, dist (lurothWord' (pref n).val 0) x ≤ ((2 : ℝ)⁻¹) ^ n := by
          intro n
          have hP := (pref n).2.2
          have hsc := wordScale_pos_and_le (pref n).val (fun c hc => by have := hP.1 c hc; omega)
          obtain ⟨z, hz, hzx⟩ := hP.2
          rw [← hzx, lurothWord'_affine _ z, Real.dist_eq, abs_of_nonpos (by nlinarith [hz.1, hsc.1])]
          calc -(lurothWord' (pref n).val 0 - (lurothWord' (pref n).val 0 + wordScale (pref n).val * z))
              = wordScale (pref n).val * z := by ring
            _ ≤ wordScale (pref n).val * 1 := mul_le_mul_of_nonneg_left (le_trans hz.2 hdiam_lt_one.le) hsc.1.le
            _ = wordScale (pref n).val := mul_one _
            _ ≤ ((2 : ℝ)⁻¹) ^ (pref n).val.length := hsc.2
            _ = ((2 : ℝ)⁻¹) ^ n := by rw [(pref n).2.1]
        have hzero : Filter.Tendsto (fun n => ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hzero (Iio_mem_nhds hε))
        exact ⟨N, fun n hn => lt_of_le_of_lt (hdist_le n) (hN n hn)⟩
      have hx_eq : x = lurothValue seq := tendsto_nhds_unique htend_x htend_val
      exact hnot_mem (subset_closure ⟨seq, fun i => ⟨by have := hseq_prop i; omega, hseq_prop i⟩, hx_eq⟩)
    lBridge := lB
    rBridge := rB
    lBridge_ge := fun n => by
      have hp := nthLower_prop k 0 n
      have hd_ge : k ≤ (gapPair n).2 := hp.2.2
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => by have := hp.2.1 c hc; omega)
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) + 1 := by linarith
      have hk_le_d : (k : ℝ) ≤ ((gapPair n).2 : ℝ) := by exact_mod_cast hd_ge
      dsimp [gfn, lB]
      rw [lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ)),
          lurothWord'_affine _ (lurothBranch' ((gapPair n).2 + 1) (diameter k))]
      unfold lurothBranch'
      push_cast
      have hne3 : 1 - diameter k ≠ 0 := by linarith
      have hgap_eq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ)) -
          (lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 *
            (1 / (((gapPair n).2 : ℝ) + 1) + ((((gapPair n).2 : ℝ) + 1) * (((gapPair n).2 : ℝ) + 1 - 1))⁻¹ * diameter k)) =
          wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
        rw [← gap_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd1_pos.ne']; ring
      have hlb_eq : wordScale (gapPair n).1 *
          (1 / (((gapPair n).2 : ℝ) + 1) + ((((gapPair n).2 : ℝ) + 1) * (((gapPair n).2 : ℝ) + 1 - 1))⁻¹ * diameter k) =
          wordScale (gapPair n).1 * ((((gapPair n).2 : ℝ) + diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
        rw [lb_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd1_pos.ne']
      rw [hgap_eq, hlb_eq]
      have hcalc : ((k : ℝ) + diameter k) / (1 - diameter k) *
          (wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) =
          wordScale (gapPair n).1 * (((k : ℝ) + diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
        calc ((k : ℝ) + diameter k) / (1 - diameter k) *
              (wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))))
            = wordScale (gapPair n).1 * (((1 - diameter k) * (1 - diameter k)⁻¹) *
                (((k : ℝ) + diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) := by ring
          _ = wordScale (gapPair n).1 * (1 * (((k : ℝ) + diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) := by
              rw [mul_inv_cancel₀ hne3]
          _ = wordScale (gapPair n).1 * (((k : ℝ) + diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by ring
      rw [hcalc]
      refine mul_le_mul_of_nonneg_left ?_ hsc.1.le
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hd_pos hd1_pos).le
    rBridge_ge := fun n => by
      have hp := nthLower_prop k 0 n
      have hd_ge : k ≤ (gapPair n).2 := hp.2.2
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => by have := hp.2.1 c hc; omega)
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
      have hd_sub1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ((gapPair n).2 : ℝ) by exact_mod_cast (by omega : 2 ≤ (gapPair n).2)]
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) + 1 := by linarith
      dsimp [gfn, rB]
      rw [lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ)),
          lurothWord'_affine _ (lurothBranch' ((gapPair n).2 + 1) (diameter k))]
      unfold lurothBranch'
      push_cast
      have hne4 : 1 - diameter k ≠ 0 := by linarith
      have hgap_eq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ)) -
          (lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 *
            (1 / (((gapPair n).2 : ℝ) + 1) + ((((gapPair n).2 : ℝ) + 1) * (((gapPair n).2 : ℝ) + 1 - 1))⁻¹ * diameter k)) =
          wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
        rw [← gap_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd1_pos.ne']; ring
      have hrb_eq : wordScale (gapPair n).1 *
          (1 / ((gapPair n).2 : ℝ) + (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k - 1 / ((gapPair n).2 : ℝ)) =
          wordScale (gapPair n).1 * (diameter k / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))) := by
        rw [rb_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd_sub1_pos.ne']
      rw [hgap_eq, hrb_eq]
      have hcalc : diameter k / (1 - diameter k) *
          (wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) =
          wordScale (gapPair n).1 * (diameter k / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
        calc diameter k / (1 - diameter k) *
              (wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))))
            = wordScale (gapPair n).1 * (((1 - diameter k) * (1 - diameter k)⁻¹) *
                (diameter k / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) := by ring
          _ = wordScale (gapPair n).1 * (1 * (diameter k / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))) := by
              rw [mul_inv_cancel₀ hne4]
          _ = wordScale (gapPair n).1 * (diameter k / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by ring
      rw [hcalc]
      refine mul_le_mul_of_nonneg_left ?_ hsc.1.le
      exact div_le_div_of_nonneg_left hdiam_pos.le (mul_pos hd_pos hd_sub1_pos) (by nlinarith)
    lBridge_in_hull := fun n => by
      have hp := nthLower_prop k 0 n
      dsimp [gfn, lB]
      rw [lurothWord'_affine _ (lurothBranch' ((gapPair n).2 + 1) (diameter k))]
      have heq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * lurothBranch' ((gapPair n).2 + 1) (diameter k) -
          wordScale (gapPair n).1 * lurothBranch' ((gapPair n).2 + 1) (diameter k) = lurothWord' (gapPair n).1 0 := by ring
      rw [heq]
      exact (lurothWord'_maps_Icc_lower k hk (gapPair n).1 hp.2.1 ⟨le_rfl, hdiam_pos.le⟩).1
    rBridge_in_hull := fun n => by
      have hp := nthLower_prop k 0 n
      dsimp [gfn, rB]
      rw [lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ))]
      have heq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ)) +
          wordScale (gapPair n).1 * (lurothBranch' (gapPair n).2 (diameter k) - 1 / ((gapPair n).2 : ℝ)) =
          lurothWord' (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k)) := by
        rw [lurothWord'_affine (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k))]; ring
      rw [heq]
      exact (lurothWord'_maps_Icc_lower k hk (gapPair n).1 hp.2.1
        (lurothBranch'_maps_Icc_lower k hk (gapPair n).2 hp.2.2 ⟨hdiam_pos.le, le_rfl⟩)).2
    lBridge_avoid_earlier := fun n m hmn => by
      have hpn := nthLower_prop k 0 n
      have hpm := nthLower_prop k 0 m
      have hwt := nthLower_weight_mono k 0 m n hmn
      dsimp [gfn, lB]
      have himg : Set.Icc (lurothWord' (gapPair n).1 (lurothBranch' ((gapPair n).2 + 1) (diameter k)) -
            wordScale (gapPair n).1 * lurothBranch' ((gapPair n).2 + 1) (diameter k))
            (lurothWord' (gapPair n).1 (lurothBranch' ((gapPair n).2 + 1) (diameter k))) =
          lurothWord' (gapPair n).1 '' Set.Icc 0 (lurothBranch' ((gapPair n).2 + 1) (diameter k)) := by
        rw [← lurothWord'_image_Icc (gapPair n).1 (fun c hc => by have := hpn.2.1 c hc; omega)]
        congr 1
        rw [lurothWord'_affine (gapPair n).1 (lurothBranch' ((gapPair n).2 + 1) (diameter k))]
        ring
      rw [himg]
      exact avoid_earlier_lower_aux k hk (gapPair m).1 (gapPair n).1 hpm.2.1 hpn.2.1
        (gapPair m).2 (gapPair n).2 hpm.2.2 hpn.2.2 hwt _ (Or.inl Set.Subset.rfl)
    rBridge_avoid_earlier := fun n m hmn => by
      have hpn := nthLower_prop k 0 n
      have hpm := nthLower_prop k 0 m
      have hwt := nthLower_weight_mono k 0 m n hmn
      dsimp [gfn, rB]
      have himg : Set.Icc (lurothWord' (gapPair n).1 (1 / ((gapPair n).2 : ℝ)))
            (lurothWord' (gapPair n).1 (1 / ((gapPair n).2 : ℝ)) +
              wordScale (gapPair n).1 * (lurothBranch' (gapPair n).2 (diameter k) - 1 / ((gapPair n).2 : ℝ))) =
          lurothWord' (gapPair n).1 '' Set.Icc (1 / ((gapPair n).2 : ℝ)) (lurothBranch' (gapPair n).2 (diameter k)) := by
        rw [← lurothWord'_image_Icc (gapPair n).1 (fun c hc => by have := hpn.2.1 c hc; omega)]
        congr 1
        rw [lurothWord'_affine (gapPair n).1 (1 / ((gapPair n).2 : ℝ)),
            lurothWord'_affine (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k))]
        ring
      rw [himg]
      exact avoid_earlier_lower_aux k hk (gapPair m).1 (gapPair n).1 hpm.2.1 hpn.2.1
        (gapPair m).2 (gapPair n).2 hpm.2.2 hpn.2.2 hwt _ (Or.inr Set.Subset.rfl)
  }, rfl, rfl, fun n => by
    have hp := nthLower_prop k 0 n
    have hd_ge : k ≤ (gapPair n).2 := hp.2.2
    have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => by have := hp.2.1 c hc; omega)
    have hsc_le1 : wordScale (gapPair n).1 ≤ 1 := le_trans hsc.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
    have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) + 1 := by linarith
    have hd_ge3 : (3 : ℝ) ≤ ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 3 ≤ (gapPair n).2)
    dsimp [gfn]
    rw [lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ)),
        lurothWord'_affine _ (lurothBranch' ((gapPair n).2 + 1) (diameter k))]
    unfold lurothBranch'
    push_cast
    have hgap_eq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ)) -
        (lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 *
          (1 / (((gapPair n).2 : ℝ) + 1) + ((((gapPair n).2 : ℝ) + 1) * (((gapPair n).2 : ℝ) + 1 - 1))⁻¹ * diameter k)) =
        wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) := by
      rw [← gap_eq_lower ((gapPair n).2 : ℝ) (diameter k) hd_pos.ne' hd1_pos.ne']; ring
    rw [hgap_eq]
    have h12 : (12 : ℝ) ≤ ((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1) := by nlinarith
    have hdiv_lt : (1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)) < 1 - diameter k := by
      calc (1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))
          ≤ (1 - diameter k) / 12 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h12
        _ < 1 - diameter k := by linarith
    calc wordScale (gapPair n).1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)))
        ≤ 1 * ((1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hsc_le1 (div_nonneg (by linarith) (mul_pos hd_pos hd1_pos).le)
      _ = (1 - diameter k) / (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) + 1)) := one_mul _
      _ < 1 - diameter k := hdiv_lt⟩
