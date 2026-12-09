-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.prefix_endpoint_left_isolated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T11:05:32.430659+00:00
-- url     : https://prove2.me/submissions/ee98f190-0f54-4298-abbc-622b66047caf

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
import Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc
import Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private lemma lurothWord_bounds (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    0 ≤ lurothWord w 0 ∧ lurothWord w 0 ≤ diameter k := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  have hdiam_nonneg : 0 ≤ diameter k := by
    unfold diameter
    exact div_nonneg (by linarith) hdenom_pos.le
  induction w with
  | nil => exact ⟨le_rfl, hdiam_nonneg⟩
  | cons d w' ih =>
    have hdw : k ≤ d := hw d List.mem_cons_self
    have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    have hd_ge : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdw
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    change 0 ≤ lurothBranch d (lurothWord w' 0) ∧ lurothBranch d (lurothWord w' 0) ≤ diameter k
    unfold lurothBranch
    refine ⟨add_nonneg (div_nonneg zero_le_one hd_pos.le)
      (mul_nonneg (inv_nonneg.mpr (mul_pos hd_pos hd1_pos).le) ih'.1), ?_⟩
    have h1 : 1 / (d : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hd_ge
    have h2 : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * lurothWord w' 0 ≤ ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * diameter k := by
      apply mul_le_mul _ ih'.2 ih'.1 (inv_nonneg.mpr (mul_pos hk_pos hk1_pos).le)
      exact inv_anti₀ (mul_pos hk_pos hk1_pos) (mul_le_mul hd_ge (by linarith) hk1_pos.le hd_pos.le)
    have hfix : 1 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1))⁻¹ * diameter k = diameter k := by
      unfold diameter
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      have hdenom_ne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
      field_simp
      ring
    linarith

private lemma lurothValue_succ (k : ℕ) (hk : 2 ≤ k) (seq : ℕ → ℕ) (hseq : ∀ i, k ≤ seq i) :
    lurothValue seq = lurothBranch (seq 0) (lurothValue (fun i => seq (i + 1))) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by
    have : k ≤ seq i := hseq i
    have : (2 : ℝ) ≤ (k : ℝ) := hk_real
    have : (k : ℝ) ≤ (seq i : ℝ) := by exact_mod_cast hseq i
    linarith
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

theorem solution (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    ∃ δ > 0, ∀ y ∈ closure (lowerDigitSet k), lurothWord w 0 - δ < y → lurothWord w 0 ≤ y := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter
    rw [div_lt_one hdenom_pos]
    nlinarith
  have hk2 : 2 ≤ k := by omega
  induction w with
  | nil =>
    refine ⟨1, one_pos, fun y hy _ => ?_⟩
    exact (closure_lowerDigitSet_subset_Icc k hk2 hy).1
  | cons d w' ih =>
    have hdw : k ≤ d := hw d List.mem_cons_self
    have hw' : ∀ x ∈ w', k ≤ x := fun x hx => hw x (List.mem_cons_of_mem d hx)
    obtain ⟨δ', hδ'_pos, hih⟩ := ih hw'
    have hd_ge : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdw
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    let s : ℝ := ((d : ℝ) * ((d : ℝ) - 1))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (mul_pos hd_pos hd1_pos)
    let δ₁ : ℝ := (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1))
    have hδ₁_pos : 0 < δ₁ := div_pos (by linarith) (by positivity)
    let δ : ℝ := min (s * δ') δ₁
    have hδ_pos : 0 < δ := lt_min (mul_pos hs_pos hδ'_pos) hδ₁_pos
    refine ⟨δ, hδ_pos, ?_⟩
    have hclosed : IsClosed (Set.Iic (lurothWord (d :: w') 0 - δ) ∪ Set.Ici (lurothWord (d :: w') 0)) :=
      isClosed_Iic.union isClosed_Ici
    have hsub : lowerDigitSet k ⊆ Set.Iic (lurothWord (d :: w') 0 - δ) ∪ Set.Ici (lurothWord (d :: w') 0) := by
      rintro x ⟨seq, hseq, rfl⟩
      have hval := lurothValue_succ k hk2 seq (fun i => (hseq i).2)
      set z : ℝ := lurothValue (fun i => seq (i + 1))
      have hz_mem : z ∈ lowerDigitSet k := ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
      have hz_ioc := lowerDigitSet_subset_Ioc k hk2 hz_mem
      have hw'_bd := lurothWord_bounds k hk w' hw'
      rw [hval]
      rcases lt_trichotomy (seq 0) d with hlt | heq | hgt
      · right
        have hs0_ge : (k : ℝ) ≤ (seq 0 : ℝ) := by exact_mod_cast (hseq 0).2
        have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by linarith
        have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith
        have hd_ge_s1_aux : (seq 0 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : seq 0 + 1 ≤ d)
        have hd_ge_s1 : (seq 0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        have hleft : lurothWord (d :: w') 0 ≤ 1 / ((d : ℝ) - 1) := by
          change lurothBranch d (lurothWord w' 0) ≤ 1 / ((d : ℝ) - 1)
          unfold lurothBranch
          have h1 : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * lurothWord w' 0 ≤ ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (le_trans hw'_bd.2 hdiam_lt_one.le) hs_pos.le
          have h2 : 1 / (d : ℝ) + ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * 1 = 1 / ((d : ℝ) - 1) := by
            have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
            have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
            field_simp
            ring
          linarith
        have hright : 1 / ((d : ℝ) - 1) < lurothBranch (seq 0) z := by
          have hinv : 1 / ((d : ℝ) - 1) ≤ 1 / (seq 0 : ℝ) := one_div_le_one_div_of_le hs0_pos hd_ge_s1
          have hterm : 0 < ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * z :=
            mul_pos (inv_pos.mpr (mul_pos hs0_pos hs01_pos)) hz_ioc.1
          unfold lurothBranch
          linarith
        exact le_of_lt (lt_of_le_of_lt hleft hright)
      · rw [heq]
        by_cases hle : lurothWord w' 0 ≤ z
        · right
          change lurothBranch d (lurothWord w' 0) ≤ lurothBranch d z
          unfold lurothBranch
          linarith [mul_le_mul_of_nonneg_left hle hs_pos.le]
        · have hz_lt : z ≤ lurothWord w' 0 - δ' := by
            by_contra hcon
            push_neg at hcon
            exact hle (hih z (subset_closure hz_mem) hcon)
          left
          change lurothBranch d z ≤ lurothBranch d (lurothWord w' 0) - δ
          unfold lurothBranch
          have hmul : s * z ≤ s * (lurothWord w' 0 - δ') := mul_le_mul_of_nonneg_left hz_lt hs_pos.le
          have hδ_le : δ ≤ s * δ' := min_le_left _ _
          dsimp [s] at hmul hδ_le
          linarith
      · left
        have hs0_ge : (d : ℝ) + 1 ≤ (seq 0 : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ seq 0)
        have h1 : 1 / (seq 0 : ℝ) ≤ 1 / ((d : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hs0_ge
        have h2 : ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * z ≤ (((d : ℝ) + 1) * (d : ℝ))⁻¹ * diameter k := by
          apply mul_le_mul _ hz_ioc.2 hz_ioc.1.le (inv_nonneg.mpr (by positivity))
          exact inv_anti₀ (by positivity) (mul_le_mul hs0_ge (by linarith) hd_pos.le (by positivity))
        have h3 : 1 / ((d : ℝ) + 1) + (((d : ℝ) + 1) * (d : ℝ))⁻¹ * diameter k = 1 / (d : ℝ) - δ₁ := by
          dsimp [δ₁]
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        have h4 : 1 / (d : ℝ) ≤ lurothWord (d :: w') 0 := by
          change 1 / (d : ℝ) ≤ lurothBranch d (lurothWord w' 0)
          unfold lurothBranch
          linarith [mul_nonneg hs_pos.le hw'_bd.1]
        have hδ_le : δ ≤ δ₁ := min_le_right _ _
        change lurothBranch (seq 0) z ≤ lurothWord (d :: w') 0 - δ
        unfold lurothBranch
        linarith
    have hclos := hclosed.closure_subset_iff.mpr hsub
    intro y hy hlt
    rcases hclos hy with hle | hge
    · rw [Set.mem_Iic] at hle
      linarith
    · rw [Set.mem_Ici] at hge
      exact hge
