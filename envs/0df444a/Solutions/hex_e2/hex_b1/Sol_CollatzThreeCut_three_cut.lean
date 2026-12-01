-- Prove2me | solution 1 for CollatzThreeCut.three_cut
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-30T14:52:39.369364+00:00
-- url     : https://prove2.me/submissions/8b9a3e5a-b6a3-40d9-984e-44fb0921ef1e

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

theorem solution
    {x0 x1 x2 e0 e1 : ℤ} {m0 m1 n0 n1 : ℕ}
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (he0 : 0 < e0) (he1 : 0 < e1)
    (cx0 : IsCoprime x0 6) (cx1 : IsCoprime x1 6) (cx2 : IsCoprime x2 6)
    (ce0 : IsCoprime e0 6) (ce1 : IsCoprime e1 6)
    (h0 : 2 ^ m0 * x1 - 3 ^ n0 * x0 = 35 * e0)
    (h1 : 2 ^ m1 * x2 - 3 ^ n1 * x1 = 35 * e1) :
    let R : ℤ := e1 * 3 ^ n0 * x0 - e0 * 3 ^ n1 * x1
    R = e1 * 2 ^ m0 * x1 - e0 * 2 ^ m1 * x2 ∧
      (2 ^ min m0 m1 * 3 ^ min n0 n1 ∣ R) ∧
      (m0 ≠ m1 → ¬ 2 ^ (min m0 m1 + 1) ∣ R) ∧
      (n0 ≠ n1 → ¬ 3 ^ (min n0 n1 + 1) ∣ R) ∧
      ((m0 ≠ m1 ∨ n0 ≠ n1) →
        R ≠ 0 ∧
          (2 : ℤ) ^ min m0 m1 < max e0 e1 * 3 ^ (max n0 n1 - min n0 n1) * max x0 x1 ∧
          (3 : ℤ) ^ min n0 n1 < max e0 e1 * 2 ^ (max m0 m1 - min m0 m1) * max x1 x2) := by
  have pow_split (p : ℤ) {k l : ℕ} (h : k ≤ l) :
      p ^ l = p ^ k * p ^ (l - k) := by
    calc
      p ^ l = p ^ (k + (l - k)) :=
        congrArg (fun j : ℕ => p ^ j) (Nat.add_sub_of_le h).symm
      _ = _ := pow_add p k (l - k)
  
  have factor_pow_difference (p a b : ℤ) (k l : ℕ) :
      p ^ k * a - p ^ l * b =
        p ^ min k l * (p ^ (k - min k l) * a - p ^ (l - min k l) * b) := by
    calc
      _ = (p ^ min k l * p ^ (k - min k l)) * a -
          (p ^ min k l * p ^ (l - min k l)) * b :=
        congrArg₂ (fun q r : ℤ => q * a - r * b)
          (pow_split p (min_le_left k l)) (pow_split p (min_le_right k l))
      _ = _ := by ring
  
  have pow_difference_dvd (p a b : ℤ) (k l : ℕ) :
      p ^ min k l ∣ p ^ k * a - p ^ l * b :=
    ⟨_, factor_pow_difference p a b k l⟩
  
  have pow_difference_not_dvd_succ_of_lt
      {p a b : ℤ} {k l : ℕ} (hp : p ≠ 0) (hp1 : ¬ p ∣ (1 : ℤ))
      (ha : IsCoprime p a) (hk : k < l) :
      ¬ p ^ (k + 1) ∣ p ^ k * a - p ^ l * b := by
    rintro ⟨z, hz⟩
    have ht : p ^ k * (a - p ^ (l - k) * b) = p ^ k * (p * z) := by
      calc
        p ^ k * (a - p ^ (l - k) * b) = p ^ k * a - p ^ l * b := by
          rw [pow_split p hk.le]
          ring
        _ = p ^ (k + 1) * z := hz
        _ = p ^ k * (p * z) := by rw [pow_succ, mul_assoc]
    have ht' : a - p ^ (l - k) * b = p * z :=
      mul_left_cancel₀ (pow_ne_zero _ hp) ht
    have h1 : 1 ≤ l - k := by omega
    have hw : p ^ (l - k) = p * p ^ (l - k - 1) := by
      simpa only [pow_one] using (pow_split p h1)
    rw [hw] at ht'
    have hdiv : p ∣ a := by
      refine ⟨z + p ^ (l - k - 1) * b, ?_⟩
      calc
        a = p * z + (p * p ^ (l - k - 1)) * b := by omega
        _ = _ := by ring
    exact hp1 (ha.dvd_of_dvd_mul_left (by simpa only [mul_one] using hdiv))
  
  have pow_difference_not_dvd_succ
      {p a b : ℤ} {k l : ℕ} (hp : p ≠ 0) (hp1 : ¬ p ∣ (1 : ℤ))
      (ha : IsCoprime p a) (hb : IsCoprime p b) (h : k ≠ l) :
      ¬ p ^ (min k l + 1) ∣ p ^ k * a - p ^ l * b := by
    rcases lt_or_gt_of_ne h with hkl | hlk
    · simpa only [min_eq_left hkl.le] using
        (pow_difference_not_dvd_succ_of_lt (b := b) hp hp1 ha hkl)
    · intro hd
      apply pow_difference_not_dvd_succ_of_lt (b := a) hp hp1 hb hlk
      rw [min_eq_right hlk.le] at hd
      have hneg := Int.dvd_neg.mpr hd
      have hs : -(p ^ k * a - p ^ l * b) = p ^ l * b - p ^ k * a := by ring
      rw [hs] at hneg
      exact hneg
  
  have two_three_coprime : IsCoprime (2 : ℤ) 3 := by
    refine ⟨-1, 1, ?_⟩
    norm_num
  
  have coprime_two_of_six {z : ℤ} (hz : IsCoprime z 6) : IsCoprime (2 : ℤ) z := by
    have h : IsCoprime z ((2 : ℤ) * 3) := by
      simpa only [show (2 : ℤ) * 3 = 6 by norm_num] using hz
    exact h.of_mul_right_left.symm
  
  have coprime_three_of_six {z : ℤ} (hz : IsCoprime z 6) : IsCoprime (3 : ℤ) z := by
    have h : IsCoprime z ((2 : ℤ) * 3) := by
      simpa only [show (2 : ℤ) * 3 = 6 by norm_num] using hz
    exact h.of_mul_right_right.symm
  
  have two_not_dvd_one : ¬ (2 : ℤ) ∣ 1 := by
    intro h
    have hr := Int.emod_eq_zero_of_dvd h
    norm_num at hr
  
  have three_not_dvd_one : ¬ (3 : ℤ) ∣ 1 := by
    intro h
    have hr := Int.emod_eq_zero_of_dvd h
    norm_num at hr
  
  have difference_bound {s A B C : ℤ}
      (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hAC : A ≤ C) (hBC : B ≤ C)
      (hn : A - B ≠ 0) (hd : s ∣ A - B) : s < C := by
    obtain ⟨z, hz⟩ := hd
    have hz0 : z ≠ 0 := by
      intro he
      apply hn
      simpa only [he, mul_zero] using hz
    rcases lt_or_gt_of_ne hz0 with hneg | hpos
    · have hm : s * z ≤ -s := by
        simpa only [mul_neg, mul_one] using
          (mul_le_mul_of_nonneg_left (show z ≤ (-1 : ℤ) by omega) hs.le)
      omega
    · have hm : s ≤ s * z := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z by omega) hs.le)
      omega
  
  have normalized_bound {p s a b v w : ℤ} {k l : ℕ}
      (hp : 1 ≤ p) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
      (hv : 0 < v) (hw : 0 < w)
      (hR : v * p ^ k * a - w * p ^ l * b ≠ 0)
      (hd : s * p ^ min k l ∣ v * p ^ k * a - w * p ^ l * b) :
      s < max v w * p ^ (max k l - min k l) * max a b := by
    let A : ℤ := v * p ^ (k - min k l) * a
    let B : ℤ := w * p ^ (l - min k l) * b
    have hp0 : 0 < p := by omega
    have hfac : v * p ^ k * a - w * p ^ l * b = p ^ min k l * (A - B) := by
      calc
        _ = p ^ k * (v * a) - p ^ l * (w * b) := by ring
        _ = p ^ min k l * (A - B) := by
          rw [factor_pow_difference]
          dsimp [A, B]
          ring
    have hNZ : A - B ≠ 0 := by
      intro hz
      apply hR
      rw [hfac, hz, mul_zero]
    have hsDiv : s ∣ A - B := by
      obtain ⟨z, hz⟩ := hd
      refine ⟨z, mul_left_cancel₀ (pow_ne_zero (min k l) hp0.ne') ?_⟩
      calc
        p ^ min k l * (A - B) = v * p ^ k * a - w * p ^ l * b := hfac.symm
        _ = (s * p ^ min k l) * z := hz
        _ = p ^ min k l * (s * z) := by ring
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hgap1 : k - min k l ≤ (max k l - min k l) := by
      exact Nat.sub_le_sub_right (le_max_left k l) _
    have hgap2 : l - min k l ≤ (max k l - min k l) := by
      exact Nat.sub_le_sub_right (le_max_right k l) _
    have hE : 0 ≤ max v w := le_trans hv.le (le_max_left _ _)
    have hP : 0 ≤ p ^ (max k l - min k l) := (pow_pos hp0 _).le
    have hAmax : A ≤ max v w * p ^ (max k l - min k l) * max a b := by
      dsimp only [A]
      exact mul_le_mul
        (mul_le_mul (le_max_left v w) (pow_le_pow_right₀ hp hgap1)
          (pow_pos hp0 _).le hE) (le_max_left a b) ha.le (mul_nonneg hE hP)
    have hBmax : B ≤ max v w * p ^ (max k l - min k l) * max a b := by
      dsimp only [B]
      exact mul_le_mul
        (mul_le_mul (le_max_right v w) (pow_le_pow_right₀ hp hgap2)
          (pow_pos hp0 _).le hE) (le_max_right a b) hb.le (mul_nonneg hE hP)
    exact difference_bound hs hA hB hAmax hBmax hNZ hsDiv
  
  have alternate_binary
      {x0 x1 x2 e0 e1 : ℤ} {m0 m1 n0 n1 : ℕ}
      (h0 : 2 ^ m0 * x1 - 3 ^ n0 * x0 = 35 * e0)
      (h1 : 2 ^ m1 * x2 - 3 ^ n1 * x1 = 35 * e1) :
      e1 * 3 ^ n0 * x0 - e0 * 3 ^ n1 * x1 =
        e1 * 2 ^ m0 * x1 - e0 * 2 ^ m1 * x2 := by
    have h := congrArg₂ (fun a b : ℤ => e1 * a - e0 * b) h0 h1
    have h' :
        e1 * (2 ^ m0 * x1 - 3 ^ n0 * x0) -
          e0 * (2 ^ m1 * x2 - 3 ^ n1 * x1) = 0 := by
      calc
        _ = e1 * (35 * e0) - e0 * (35 * e1) := h
        _ = 0 := by ring
    calc
      _ = (e1 * 2 ^ m0 * x1 - e0 * 2 ^ m1 * x2) -
          (e1 * (2 ^ m0 * x1 - 3 ^ n0 * x0) -
            e0 * (2 ^ m1 * x2 - 3 ^ n1 * x1)) := by ring
      _ = _ := by rw [h', sub_zero]
  
  dsimp only
  let R : ℤ := e1 * 3 ^ n0 * x0 - e0 * 3 ^ n1 * x1
  let S : ℤ := e1 * 2 ^ m0 * x1 - e0 * 2 ^ m1 * x2
  change R = S ∧ _
  have hRS : R = S := alternate_binary h0 h1
  have hr : R = 3 ^ n0 * (e1 * x0) - 3 ^ n1 * (e0 * x1) := by
    unfold R
    ring
  have hs : S = 2 ^ m0 * (e1 * x1) - 2 ^ m1 * (e0 * x2) := by
    unfold S
    ring
  have h2 : (2 : ℤ) ^ min m0 m1 ∣ R := by
    rw [hRS, hs]
    exact pow_difference_dvd 2 _ _ m0 m1
  have h3 : (3 : ℤ) ^ min n0 n1 ∣ R := by
    rw [hr]
    exact pow_difference_dvd 3 _ _ n0 n1
  have hcop : IsCoprime ((2 : ℤ) ^ min m0 m1) ((3 : ℤ) ^ min n0 n1) :=
    two_three_coprime.pow_left.pow_right
  have hD := hcop.mul_dvd h2 h3
  have hM (hm : m0 ≠ m1) : ¬ (2 : ℤ) ^ (min m0 m1 + 1) ∣ R := by
    rw [hRS, hs]
    exact pow_difference_not_dvd_succ (by norm_num) two_not_dvd_one
      ((coprime_two_of_six ce1).mul_right (coprime_two_of_six cx1))
      ((coprime_two_of_six ce0).mul_right (coprime_two_of_six cx2)) hm
  have hN (hn : n0 ≠ n1) : ¬ (3 : ℤ) ^ (min n0 n1 + 1) ∣ R := by
    rw [hr]
    exact pow_difference_not_dvd_succ (by norm_num) three_not_dvd_one
      ((coprime_three_of_six ce1).mul_right (coprime_three_of_six cx0))
      ((coprime_three_of_six ce0).mul_right (coprime_three_of_six cx1)) hn
  refine ⟨hRS, hD, hM, hN, ?_⟩
  intro h
  have hR : R ≠ 0 := by
    intro hz
    rcases h with hm | hn
    · apply hM hm
      rw [hz]
      exact Int.dvd_zero _
    · apply hN hn
      rw [hz]
      exact Int.dvd_zero _
  have hS : S ≠ 0 := fun hz => hR (hRS.trans hz)
  have hDS : (3 : ℤ) ^ min n0 n1 * (2 : ℤ) ^ min m0 m1 ∣ S := by
    rw [mul_comm ((3 : ℤ) ^ min n0 n1) ((2 : ℤ) ^ min m0 m1), ← hRS]
    exact hD
  refine ⟨hR, ?_, ?_⟩
  · simpa only [max_comm e1 e0] using
      (normalized_bound (p := 3) (s := (2 : ℤ) ^ min m0 m1)
        (a := x0) (b := x1) (v := e1) (w := e0) (k := n0) (l := n1)
        (by norm_num) (by positivity) hx0 hx1 he1 he0 hR hD)
  · simpa only [max_comm e1 e0] using
      (normalized_bound (p := 2) (s := (3 : ℤ) ^ min n0 n1)
        (a := x1) (b := x2) (v := e1) (w := e0) (k := m0) (l := m1)
        (by norm_num) (by positivity) hx1 hx2 he1 he0 hS hDS)

