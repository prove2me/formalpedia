-- Prove2me | solution 1 for BOLDSelect.Balance.bold_total_balance_rate_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:41:10.940374+00:00
-- url     : https://prove2.me/submissions/0800b653-957a-4d62-a98d-ff6bd2d22a83

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_2a.hex_d2.Thm_BOLDSelect_Balance_balanceSum_gaussian_gt_one_iff
import Theorems.hex_d2.hex_6c.Thm_BOLDSelect_Balance_balanceSum_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma l5_cnt_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (z : Fin M) :
    sampleCount xs (t + 1) z = sampleCount xs t z + if xs t = z then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma l5_S_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (b : Fin M) (s : Fin M → ℝ) (hb : xs t ≠ b) :
    ∑ x ∈ Finset.univ.erase b, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x +
        (2 * (sampleCount xs t (xs t) : ℝ) + 1) / s (xs t) := by
  have h : ∀ x, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      (sampleCount xs t x : ℝ) ^ 2 / s x +
        if xs t = x then (2 * (sampleCount xs t (xs t) : ℝ) + 1) / s (xs t) else 0 := by
    intro x
    rw [l5_cnt_succ]
    split_ifs with hx
    · subst hx; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)]

lemma l5_S_same {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (b : Fin M) (s : Fin M → ℝ) (hb : xs t = b) :
    ∑ x ∈ Finset.univ.erase b, (sampleCount xs (t + 1) x : ℝ) ^ 2 / s x =
      ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x := by
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [l5_cnt_succ, if_neg (by rw [hb]; exact (Finset.ne_of_mem_erase hx).symm)]
  simp

lemma l5_argmax_ne {M : ℕ} (θ : Fin M → ℝ) (b : Fin M) (hb : argmaxSet θ = {b}) :
    ∀ x, x ≠ b → θ x ≠ θ b := by
  intro x hx he
  have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
  have hxm : x ∈ argmaxSet θ := by
    unfold argmaxSet at hbm ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm ⊢
    intro z; rw [he]; exact hbm z
  rw [hb, Finset.mem_singleton] at hxm
  exact hx hxm

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b : Fin M) (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hcond : ∀ t, n0 ≤ t → argmaxSet (sampleMean θ0 w xs t) = {b} ∧
      ∀ x, c * t ≤ sampleCount xs t x) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      |(balanceSum Fam (sampleCount xs t) (sampleMean θ0 w xs t) b).toReal - 1| ≤ C / t := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set Q : ℝ := ∑ x, 1 / (s x : ℝ) with hQ
  set Ssum : ℝ := ∑ x, (s x : ℝ) with hSs
  have hQle : ∀ x, 1 / (s x : ℝ) ≤ Q := fun x =>
    Finset.single_le_sum (f := fun x => 1 / (s x : ℝ)) (fun x _ => (one_div_pos.2 (hsp x)).le)
      (Finset.mem_univ x)
  have hsle : ∀ x, (s x : ℝ) ≤ Ssum := fun x =>
    Finset.single_le_sum (f := fun x => (s x : ℝ)) (fun x _ => (hsp x).le) (Finset.mem_univ x)
  have hQ0 : 0 < Q := lt_of_lt_of_le (one_div_pos.2 (hsp b)) (hQle b)
  have hSs0 : 0 < Ssum := lt_of_lt_of_le (hsp b) (hsle b)
  set q : ℝ := 1 / Ssum with hq
  have hq0 : 0 < q := by positivity
  set S : ℕ → ℝ := fun t => ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x
    with hSdef
  set E : ℕ → ℝ := fun t => S t - (sampleCount xs t b : ℝ) ^ 2 / s b with hEdef
  set U : ℕ → ℝ := fun t => (2 * (t : ℝ) + 1) * Q with hU
  have hNpos : ∀ t, n0 ≤ t → ∀ x, 0 < sampleCount xs t x := by
    intro t ht x
    have h1 := (hcond t ht).2 x
    have : (0 : ℝ) < c * t := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast hn0.trans ht
      positivity
    exact_mod_cast lt_of_lt_of_le this h1
  have hbal : ∀ t, n0 ≤ t → (1 < balanceSum Fam (sampleCount xs t) (sampleMean θ0 w xs t) b ↔
      0 < E t) := by
    intro t ht
    rw [balanceSum_gaussian_gt_one_iff Fam s hs hFam _ _ b (hNpos t ht)
      (l5_argmax_ne _ b (hcond t ht).1)]
    simp only [hEdef, hSdef, sub_pos]
  -- the choice rule in terms of `E`
  have hpos : ∀ t, n0 ≤ t → 0 < E t → xs t = b := fun t ht h =>
    ((hX t).2 b (hcond t ht).1).1 ((hbal t ht).2 h)
  have hnonpos : ∀ t, n0 ≤ t → E t ≤ 0 → xs t ≠ b := fun t ht h =>
    ((hX t).2 b (hcond t ht).1).2 (fun h' => absurd ((hbal t ht).1 h') (not_lt.2 h)) |>.1
  -- one-step dynamics of `E`
  have hcount_le : ∀ t x, (sampleCount xs t x : ℝ) ≤ t := fun t x => by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hstep_b : ∀ t, xs t = b → E (t + 1) = E t - (2 * (sampleCount xs t b : ℝ) + 1) / s b := by
    intro t ht
    simp only [hEdef, hSdef]
    rw [l5_S_same xs t b _ ht, l5_cnt_succ, if_pos ht]
    push_cast; field_simp; ring
  have hstep_x : ∀ t, xs t ≠ b → E (t + 1) =
      E t + (2 * (sampleCount xs t (xs t) : ℝ) + 1) / s (xs t) := by
    intro t ht
    simp only [hEdef, hSdef]
    rw [l5_S_succ xs t b (fun x => (s x : ℝ)) ht, l5_cnt_succ, if_neg ht]
    push_cast; ring
  have hjump : ∀ t x, q ≤ (2 * (sampleCount xs t x : ℝ) + 1) / s x ∧
      (2 * (sampleCount xs t x : ℝ) + 1) / s x ≤ U t := by
    intro t x
    have hN0 : (0 : ℝ) ≤ sampleCount xs t x := Nat.cast_nonneg _
    constructor
    · rw [hq, div_le_div_iff₀ hSs0 (hsp x)]
      nlinarith [hsle x]
    · rw [hU]
      have h1 : (2 * (sampleCount xs t x : ℝ) + 1) ≤ 2 * (t : ℝ) + 1 := by linarith [hcount_le t x]
      calc (2 * (sampleCount xs t x : ℝ) + 1) / s x = (2 * (sampleCount xs t x : ℝ) + 1) * (1 / s x) := by
            ring
        _ ≤ (2 * (t : ℝ) + 1) * Q :=
            mul_le_mul h1 (hQle x) (by positivity) (by positivity)
  have hUmono : ∀ t, U t ≤ U (t + 1) := by
    intro t; simp only [hU]; push_cast
    nlinarith
  -- the band `|E t| ≤ U t` is invariant
  have hinv : ∀ t, n0 ≤ t → |E t| ≤ U t → |E (t + 1)| ≤ U (t + 1) := by
    intro t ht h
    rw [abs_le] at h ⊢
    rcases lt_or_ge 0 (E t) with hE | hE
    · have hb := hpos t ht hE
      rw [hstep_b t hb]
      have hj := hjump t b
      constructor <;> linarith [hUmono t, hj.1, hq0]
    · have hx := hnonpos t ht hE
      rw [hstep_x t hx]
      have hj := hjump t (xs t)
      constructor <;> linarith [hUmono t, hj.1, hq0]
  -- the band is eventually entered
  have henter : ∃ t1, n0 ≤ t1 ∧ |E t1| ≤ U t1 := by
    by_contra hno
    push Not at hno
    rcases lt_or_ge 0 (E n0) with h0 | h0
    · -- `E` stays positive and decreases by at least `q` per step
      have hk : ∀ k, 0 < E (n0 + k) ∧ E (n0 + k) ≤ E n0 - k * q := by
        intro k
        induction k with
        | zero => simp [h0]
        | succ k ih =>
          have ht : n0 ≤ n0 + k := by omega
          have hb := hpos _ ht ih.1
          have hE1 := hstep_b _ hb
          have hj := hjump (n0 + k) b
          have hout := hno (n0 + k) ht
          rw [abs_of_pos ih.1] at hout
          have hpos' : 0 < E (n0 + k + 1) := by rw [hE1]; linarith [hj.2]
          refine ⟨by rw [show n0 + (k + 1) = n0 + k + 1 by ring]; exact hpos', ?_⟩
          rw [show n0 + (k + 1) = n0 + k + 1 by ring, hE1]; push_cast; linarith [hj.1]
      obtain ⟨k, hk'⟩ := exists_nat_gt (E n0 / q)
      have := hk k
      have h2 : E n0 < k * q := by rwa [div_lt_iff₀ hq0] at hk'
      linarith [this.1, this.2]
    · have hk : ∀ k, E (n0 + k) ≤ 0 ∧ E n0 + k * q ≤ E (n0 + k) := by
        intro k
        induction k with
        | zero => simp [h0]
        | succ k ih =>
          have ht : n0 ≤ n0 + k := by omega
          have hx := hnonpos _ ht ih.1
          have hE1 := hstep_x _ hx
          have hj := hjump (n0 + k) (xs (n0 + k))
          have hout := hno (n0 + k) ht
          rw [abs_of_nonpos ih.1] at hout
          have hneg : E (n0 + k + 1) ≤ 0 := by rw [hE1]; linarith [hj.2]
          refine ⟨by rw [show n0 + (k + 1) = n0 + k + 1 by ring]; exact hneg, ?_⟩
          rw [show n0 + (k + 1) = n0 + k + 1 by ring, hE1]; push_cast; linarith [hj.1]
      obtain ⟨k, hk'⟩ := exists_nat_gt (-E n0 / q)
      have := hk k
      have h2 : -E n0 < k * q := by rwa [div_lt_iff₀ hq0] at hk'
      linarith [this.1, this.2]
  obtain ⟨t1, ht1, hband1⟩ := henter
  have hband : ∀ t, t1 ≤ t → |E t| ≤ U t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hband1
    | succ t ht ih => exact hinv t (ht1.trans ht) ih
  refine ⟨3 * s b * Q / c ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop t1] with t ht
  have hn0t : n0 ≤ t := ht1.trans ht
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast hn0.trans hn0t
  have htpos : (0 : ℝ) < t := by linarith
  have hNb := (hcond t hn0t).2 b
  have hNbpos : (0 : ℝ) < sampleCount xs t b := lt_of_lt_of_le (by positivity) hNb
  rw [balanceSum_gaussian Fam s hs hFam _ _ b (hNpos t hn0t) (l5_argmax_ne _ b (hcond t hn0t).1),
    ENNReal.toReal_ofReal (by
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun x _ => by have := hsp x; positivity))]
  have hid : (s b : ℝ) / (sampleCount xs t b : ℝ) ^ 2 *
      ∑ x ∈ Finset.univ.erase b, (sampleCount xs t x : ℝ) ^ 2 / s x - 1 =
      (s b : ℝ) / (sampleCount xs t b : ℝ) ^ 2 * E t := by
    simp only [hEdef, hSdef]; field_simp
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt (hsp b))]
  rw [hid, abs_mul, abs_of_pos (div_pos (hsp b) (pow_pos hNbpos 2))]
  have hb' := hband t ht
  have hU3 : U t ≤ 3 * t * Q := by simp only [hU]; nlinarith
  have hsq : (c * t) ^ 2 ≤ (sampleCount xs t b : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hNb 2
  calc (s b : ℝ) / (sampleCount xs t b : ℝ) ^ 2 * |E t|
      ≤ (s b : ℝ) / (c * t) ^ 2 * (3 * t * Q) := by
        apply mul_le_mul _ (hb'.trans hU3) (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left (hsp b).le (by positivity) hsq
    _ = 3 * s b * Q / c ^ 2 / t := by field_simp


