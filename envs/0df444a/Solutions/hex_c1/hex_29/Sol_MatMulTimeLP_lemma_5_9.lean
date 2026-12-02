-- Prove2me | solution 1 for MatMulTimeLP.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:45:48.437366+00:00
-- url     : https://prove2.me/submissions/ba1fcf10-f411-40b2-a95c-810bd36b0493

import Mathlib
import Definitions.hex_24.hex_29.Def_MatMulTimeLP_Chain

section
namespace MatMulTimeLP
namespace Dev
namespace L59

/-- the `i`-th summand of `bregPsi` -/
noncomputable def E (a z : ℝ) : ℝ := psi a - psi z - dpsi z * (a - z)

lemma psi_neg (t : ℝ) : psi (-t) = psi t := by simp [psi]

lemma dpsi_neg (t : ℝ) : dpsi (-t) = - dpsi t := by
  simp [dpsi, neg_div]

lemma E_neg (a z : ℝ) : E (-a) (-z) = E a z := by
  simp only [E, psi_neg, dpsi_neg]; ring

lemma dpsi_diff (z : ℝ) (hz : 0 < z) :
    dpsi z - dpsi (z / 3) = 2 * z / ((2 + z) * (6 + z)) := by
  have h1 : (0:ℝ) < z / 3 := by positivity
  unfold dpsi
  rw [abs_of_pos hz, abs_of_pos h1]
  have : (2 + z) ≠ 0 := by positivity
  have : (6 + z) ≠ 0 := by positivity
  have : (2 + z / 3) ≠ 0 := by positivity
  field_simp
  ring

lemma E_pos (a z : ℝ) (hz : 160 ≤ z) :
    1 / 2 - 2 * |a| / z ≤ E a z - E a (z / 3) := by
  have hz0 : 0 < z := by linarith
  have h1 : (0:ℝ) < z / 3 := by positivity
  have hd := dpsi_diff z hz0
  have hdle : dpsi z - dpsi (z / 3) ≤ 2 / z := by
    rw [hd, div_le_div_iff₀ (by positivity) hz0]
    nlinarith
  have hdnn : 0 ≤ dpsi z - dpsi (z / 3) := by
    rw [hd]; positivity
  have hrat : z / (2 + z) - (z / 3) / (2 + z / 3) ≤ 1 / 10 := by
    have : z / (2 + z) - (z / 3) / (2 + z / 3) = 4 * z / ((2 + z) * (6 + z)) := by
      have : (2 + z) ≠ 0 := by positivity
      have : (6 + z) ≠ 0 := by positivity
      have : (2 + z / 3) ≠ 0 := by positivity
      field_simp
      ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog : (0.69:ℝ) ≤ Real.log (1 + z / 2) - Real.log (1 + (z / 3) / 2) := by
    have hp1 : (0:ℝ) < 1 + z / 2 := by positivity
    have hp2 : (0:ℝ) < 1 + (z / 3) / 2 := by positivity
    rw [← Real.log_div hp1.ne' hp2.ne']
    have h2 : (2:ℝ) ≤ (1 + z / 2) / (1 + (z / 3) / 2) := by
      rw [le_div_iff₀ hp2]; linarith
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have ha : -(|a| * (2 / z)) ≤ a * (dpsi (z / 3) - dpsi z) := by
    have h3 : |a * (dpsi (z / 3) - dpsi z)| ≤ |a| * (2 / z) := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hdnn]
      exact mul_le_mul_of_nonneg_left hdle (abs_nonneg a)
    have := neg_abs_le (a * (dpsi (z / 3) - dpsi z))
    linarith
  have hdz : dpsi z = z / (2 * (2 + z)) := by
    unfold dpsi; rw [abs_of_pos hz0]
  have hdz3 : dpsi (z / 3) = (z / 3) / (2 * (2 + z / 3)) := by
    unfold dpsi; rw [abs_of_pos h1]
  have key : E a z - E a (z / 3) =
      (z / 3 / 2 - Real.log (1 + z / 3 / 2)) * 1 - (z / 2 - Real.log (1 + z / 2))
        + dpsi z * z - dpsi (z / 3) * (z / 3) + a * (dpsi (z / 3) - dpsi z) := by
    unfold E psi
    rw [abs_of_pos hz0, abs_of_pos h1]
    ring
  have hq : dpsi z * z - dpsi (z / 3) * (z / 3) - (z / 2 - z / 3 / 2) =
      -(z / (2 + z) - (z / 3) / (2 + z / 3)) := by
    rw [hdz, hdz3]
    have : (2 + z) ≠ 0 := by positivity
    have : (2 + z / 3) ≠ 0 := by positivity
    field_simp
    ring
  have : 2 * |a| / z = |a| * (2 / z) := by ring
  rw [key]
  nlinarith

lemma E_shrink (a z : ℝ) (hz : 160 ≤ |z|) :
    1 / 2 - 2 * |a| / |z| ≤ E a z - E a (z / 3) := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz ⊢
    exact E_pos a z hz
  · rw [abs_of_neg h] at hz ⊢
    have := E_pos (-a) (-z) hz
    have e : E (-a) (-z / 3) = E a (z / 3) := by
      have : -z / 3 = -(z / 3) := by ring
      rw [this, E_neg]
    rw [E_neg, e, abs_neg] at this
    exact this

lemma bregPsi_eq {n : ℕ} (a z : Fin n → ℝ) : bregPsi a z = ∑ i, E (a i) (z i) := by
  simp [bregPsi, bregmanSep, E]

lemma lab_ge {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (j : ℕ) (hj : 0 < j) (h : lab z i = j) :
    (2:ℝ) ^ j ≤ |z i| := by
  unfold lab at h
  have hne : ⌊|z i|⌋₊ ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; omega
  have := Nat.pow_log_le_self 2 hne
  rw [h] at this
  have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (⌊|z i|⌋₊ : ℝ) := by exact_mod_cast this
  have h3 := Nat.floor_le (abs_nonneg (z i))
  push_cast at h2
  linarith

lemma part1 {n : ℕ} (a : Fin n → ℝ) (ha : l1Norm a ≤ n) (z : Fin n → ℝ) (j : ℕ)
    (hv : Violated z j) :
    bregPsi a (shrink z j) ≤ bregPsi a z - ((bucket z j).card : ℝ) / 100 := by
  have hcard : (bucket z j).card ≤ n := by
    unfold bucket
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hv' : (160:ℝ) * n < 2 ^ j * ((bucket z j).card : ℝ) := by
    have := hv; unfold Violated at this; exact_mod_cast this
  have h2j : (160:ℝ) < 2 ^ j := by
    have hcn : ((bucket z j).card : ℝ) ≤ n := by exact_mod_cast hcard
    by_contra hc
    push Not at hc
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hc0 : (0:ℝ) ≤ ((bucket z j).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num at h2j
    · exact h
  have hpos : (0:ℝ) < 2 ^ j := by positivity
  have hsum : ∀ i, (if lab z i = j then 1 / 2 - 2 * |a i| / 2 ^ j else 0) ≤
      E (a i) (z i) - E (a i) (shrink z j i) := by
    intro i
    by_cases h : lab z i = j
    · simp only [h, if_true]
      have hs : shrink z j i = z i / 3 := by simp [shrink, h]
      rw [hs]
      have hz := lab_ge z i j hj h
      have h1 := E_shrink (a i) (z i) (by linarith)
      have h2 : 2 * |a i| / |z i| ≤ 2 * |a i| / 2 ^ j :=
        div_le_div_of_nonneg_left (by positivity) hpos hz
      linarith
    · have hs : shrink z j i = z i := by simp [shrink, h]
      simp [h, hs]
  have hB : ∑ i, (if lab z i = j then 1 / 2 - 2 * |a i| / 2 ^ j else 0) =
      ∑ i ∈ bucket z j, (1 / 2 - 2 * |a i| / 2 ^ j) := by
    classical
    unfold bucket
    rw [Finset.sum_filter]
  have hl : ∑ i ∈ bucket z j, |a i| ≤ n := by
    refine le_trans ?_ ha
    unfold l1Norm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  have hB2 : ∑ i ∈ bucket z j, (1 / 2 - 2 * |a i| / 2 ^ j) =
      ((bucket z j).card : ℝ) / 2 - 2 / 2 ^ j * ∑ i ∈ bucket z j, |a i| := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun i _ => by ring)
  have hfin : 2 / 2 ^ j * ∑ i ∈ bucket z j, |a i| ≤ ((bucket z j).card : ℝ) / 80 := by
    have h0 : 0 ≤ ∑ i ∈ bucket z j, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have : 2 / 2 ^ j * ∑ i ∈ bucket z j, |a i| ≤ 2 / 2 ^ j * n :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  have hall := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsum i)
  rw [Finset.sum_sub_distrib, ← bregPsi_eq, ← bregPsi_eq, hB, hB2] at hall
  have hc0 : (0:ℝ) ≤ ((bucket z j).card : ℝ) := Nat.cast_nonneg _
  linarith

lemma part2 {n : ℕ} (a : Fin n → ℝ) (ha : l1Norm a ≤ n) :
    ∀ (m : ℕ) (z : Fin n → ℝ) (C : ℕ),
      bregPsi a (cleanupAux m z C).1 ≤
        bregPsi a z - (((cleanupAux m z C).2 : ℝ) - C) / 100 := by
  intro m
  induction m with
  | zero => intro z C; simp [cleanupAux]
  | succ m ih =>
    intro z C
    classical
    simp only [cleanupAux]
    split_ifs with hv
    · have h1 := ih (shrink z (Nat.findGreatest (Violated z) (maxScale z))) 
        (C + (bucket z (Nat.findGreatest (Violated z) (maxScale z))).card)
      have h2 := part1 a ha z _ hv
      push_cast at h1
      linarith
    · simp

end L59
end Dev

open Dev.L59 in
theorem chk_lemma_5_9 {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : l1Norm a ≤ n) :
    (∀ (z : Fin n → ℝ) (j : ℕ), Violated z j →
      bregPsi a (shrink z j) ≤ bregPsi a z - ((bucket z j).card : ℝ) / 100) ∧
    ∀ z : Fin n → ℝ, bregPsi a (cleanup z).1 ≤ bregPsi a z - ((cleanup z).2 : ℝ) / 100 := by
  refine ⟨fun z j hv => part1 a ha z j hv, fun z => ?_⟩
  have := part2 a ha (maxScale z + 1) z 0
  unfold cleanup
  simpa using this

end MatMulTimeLP

end

theorem solution : type_of% @MatMulTimeLP.chk_lemma_5_9 := @MatMulTimeLP.chk_lemma_5_9
