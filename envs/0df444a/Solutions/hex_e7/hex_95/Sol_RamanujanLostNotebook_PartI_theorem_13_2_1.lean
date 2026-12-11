-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T22:20:12.783257+00:00
-- url     : https://prove2.me/submissions/09bfd6c3-5af9-4129-a76f-b065b88e2bd2

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_2_1`

Title: Alternating signs on the Stieltjes grid.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.2.1, p. 287.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
private noncomputable def k1321G (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => k1321G q n j + q ^ (j + 1) * k1321G q n (j + 1)

private theorem k1321G_cast (q : ℝ) (n j : ℕ) :
    (k1321G q n j : ℂ) = ch13Gaussian (q : ℂ) n j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [k1321G, ch13Gaussian]
  | succ n ih =>
    cases j <;> simp [k1321G, ch13Gaussian, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, ih]

private theorem k1321G_bounds (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) :
    0 ≤ k1321G q n j ∧ k1321G q n j ≤ (3 - q ^ j) / 2 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => norm_num [k1321G]
    | succ j =>
      have hp : q ^ (j + 1) ≤ 1 := by
        simpa using (pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith)
          (Nat.zero_le (j + 1)))
      simp only [k1321G]
      exact ⟨le_rfl, by linarith⟩
  | succ n ih =>
    cases j with
    | zero => norm_num [k1321G]
    | succ j =>
      obtain ⟨h0, h1⟩ := ih j
      obtain ⟨h2, h3⟩ := ih (j + 1)
      have hp : 0 ≤ q ^ (j + 1) := pow_nonneg hq.le _
      have hu : k1321G q n (j + 1) ≤ (3 / 2 : ℝ) := by linarith
      have hb := mul_le_mul_of_nonneg_left hu hp
      have hc : 0 ≤ q ^ j * (1 - 4 * q) :=
        mul_nonneg (pow_nonneg hq.le _) (by linarith)
      simp only [k1321G]
      constructor
      · exact add_nonneg h0 (mul_nonneg hp h2)
      · rw [pow_succ q j] at hb ⊢
        nlinarith only [h1, hb, hc]

private theorem k1321G_one_le (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) (hj : j ≤ n) : 1 ≤ k1321G q n j := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [k1321G]
  | succ n ih =>
    cases j with
    | zero => simp [k1321G]
    | succ j =>
      have ha := ih j (by omega)
      have hb := (k1321G_bounds q hq hq1 n (j + 1)).1
      simp only [k1321G]
      linarith [mul_nonneg (pow_nonneg hq.le (j + 1)) hb]

private noncomputable def k1321F (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), k1321G q n j * q ^ (j * j + j) * x ^ j

private theorem k1321F_cast (q : ℝ) (n : ℕ) (x : ℝ) :
    (k1321F q n x : ℂ) = ch13K (q : ℂ) n (x : ℂ) := by
  simp only [k1321F, ch13K, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, k1321G_cast]

private noncomputable def k1321Grid (q : ℝ) (i : ℕ) : ℝ :=
  -(q ^ (2 * i + 1))⁻¹
private theorem k1321_exp (i j : ℕ) :
    i * i + (j * j + j) =
      (2 * i + 1) * j + ((j - i) ^ 2 + (i - j) ^ 2) := by
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i + k - i = k by omega, show i - (i + k) = 0 by omega]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j + k - j = k by omega, show j - (j + k) = 0 by omega]
    ring

private theorem k1321_normalize (q : ℝ) (hq : 0 < q) (i j : ℕ) :
    q ^ (i * i) * (q ^ (j * j + j) * k1321Grid q i ^ j) =
      (-1 : ℝ) ^ j * q ^ ((j - i) ^ 2 + (i - j) ^ 2) := by
  unfold k1321Grid
  rw [show -(q ^ (2 * i + 1))⁻¹ = (-1 : ℝ) * (q ^ (2 * i + 1))⁻¹ by ring,
    mul_pow, inv_pow, ← pow_mul]
  calc
    _ = (-1 : ℝ) ^ j * (q ^ (i * i) * q ^ (j * j + j)) *
          (q ^ ((2 * i + 1) * j))⁻¹ := by ring
    _ = _ := by
      rw [← pow_add, k1321_exp i j,
        pow_add q ((2 * i + 1) * j) ((j - i) ^ 2 + (i - j) ^ 2)]
      field_simp [ne_of_gt hq]

private noncomputable def k1321T (q : ℝ) (n i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + j) * k1321G q n j * q ^ ((j - i) ^ 2 + (i - j) ^ 2)

private theorem k1321T_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n i j d : ℕ) (hd : d ≤ (j - i) ^ 2 + (i - j) ^ 2) :
    -((3 / 2 : ℝ) * q ^ d) ≤ k1321T q n i j := by
  obtain ⟨hg0, hg1⟩ := k1321G_bounds q hq hq1 n j
  have hgu : k1321G q n j ≤ (3 / 2 : ℝ) := by
    linarith [pow_nonneg hq.le j]
  have hpow : q ^ ((j - i) ^ 2 + (i - j) ^ 2) ≤ q ^ d :=
    pow_le_pow_of_le_one hq.le (by linarith) hd
  have habs : |k1321T q n i j| =
      k1321G q n j * q ^ ((j - i) ^ 2 + (i - j) ^ 2) := by
    simp [k1321T, abs_mul, abs_pow, abs_of_nonneg hq.le, abs_of_nonneg hg0]
  have hb : |k1321T q n i j| ≤ (3 / 2 : ℝ) * q ^ d := by
    rw [habs]
    exact mul_le_mul hgu hpow (pow_nonneg hq.le _) (by norm_num)
  exact (abs_le.mp hb).1

private theorem k1321_square_ge (k : ℕ) : k ≤ k ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    calc
      k + 1 = (k + 1) * 1 := by simp
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 1) ^ 2 := by rw [pow_two]

private theorem k1321_tail (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (m : ℕ) :
    (∑ j ∈ Finset.range m, (3 / 2 : ℝ) * q ^ (j + 1)) ≤
      (3 / 2 : ℝ) * q / (1 - q) := by
  have he : (∑ j ∈ Finset.range m, (3 / 2 : ℝ) * q ^ (j + 1)) * (1 - q) =
      (3 / 2 : ℝ) * q * (1 - q ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ q m]
      ring
  apply (le_div_iff₀ (show 0 < 1 - q by linarith)).2
  rw [he]
  have hp : 0 ≤ (3 / 2 : ℝ) * q * q ^ m := by positivity
  linarith

private theorem k1321_grid_sign (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n i : ℕ) (hi : i ≤ n) :
    0 < (-1 : ℝ) ^ i * k1321F q n (k1321Grid q i) := by
  let B : ℝ := (3 / 2 : ℝ) * q / (1 - q)
  have hB : B < 1 / 2 := by
    dsimp [B]
    apply (div_lt_iff₀ (show 0 < 1 - q by linarith)).2
    linarith
  have hleft : -B ≤ ∑ j ∈ Finset.range i, k1321T q n i j := by
    rw [← Finset.sum_range_reflect (k1321T q n i) i]
    calc
      -B ≤ -(∑ j ∈ Finset.range i, (3 / 2 : ℝ) * q ^ (j + 1)) :=
        neg_le_neg (k1321_tail q hq hq1 i)
      _ = ∑ j ∈ Finset.range i, -((3 / 2 : ℝ) * q ^ (j + 1)) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        apply k1321T_lower q hq hq1
        have hd : i - (i - 1 - j) = j + 1 := by omega
        rw [hd]
        have hh := k1321_square_ge (j + 1)
        omega
  have hright : -B ≤ ∑ j ∈ Finset.range (n - i), k1321T q n i (i + 1 + j) := by
    calc
      -B ≤ -(∑ j ∈ Finset.range (n - i), (3 / 2 : ℝ) * q ^ (j + 1)) :=
        neg_le_neg (k1321_tail q hq hq1 (n - i))
      _ = ∑ j ∈ Finset.range (n - i), -((3 / 2 : ℝ) * q ^ (j + 1)) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        apply k1321T_lower q hq hq1
        have hd : i + 1 + j - i = j + 1 := by omega
        rw [hd]
        have hh := k1321_square_ge (j + 1)
        omega
  have hcenter : k1321T q n i i = k1321G q n i := by
    have hs : (-1 : ℝ) ^ (i + i) = 1 := by
      rw [pow_add, ← mul_pow]
      norm_num
    simp [k1321T, hs]
  have hsplit : (∑ j ∈ Finset.range (n + 1), k1321T q n i j) =
      (∑ j ∈ Finset.range i, k1321T q n i j) + k1321T q n i i +
        (∑ j ∈ Finset.range (n - i), k1321T q n i (i + 1 + j)) := by
    have hn : n + 1 = (i + 1) + (n - i) := by omega
    rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
  have he : (-1 : ℝ) ^ i * q ^ (i * i) * k1321F q n (k1321Grid q i) =
      ∑ j ∈ Finset.range (n + 1), k1321T q n i j := by
    unfold k1321F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold k1321T
    rw [pow_add (-1 : ℝ) i j]
    calc
      _ = ((-1 : ℝ) ^ i * k1321G q n j) *
          (q ^ (i * i) * (q ^ (j * j + j) * k1321Grid q i ^ j)) := by ring
      _ = _ := by
        rw [k1321_normalize q hq i j]
        ring
  have hp : 0 < (-1 : ℝ) ^ i * q ^ (i * i) * k1321F q n (k1321Grid q i) := by
    rw [he, hsplit, hcenter]
    linarith [k1321G_one_le q hq hq1 n i hi]
  have hp' : 0 < q ^ (i * i) * ((-1 : ℝ) ^ i * k1321F q n (k1321Grid q i)) := by
    convert hp using 1 <;> ring
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (pow_pos hq _).le h)) hp'

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi : i ≤ n) :
    0 < ((-1 : ℂ) ^ i * ch13K (q : ℂ) n ((-(q ^ (2 * i + 1))⁻¹ : ℝ) : ℂ)).re := by
  have hcast : ch13K (q : ℂ) n ((-(q ^ (2 * i + 1))⁻¹ : ℝ) : ℂ) = ((k1321F q n (k1321Grid q i) : ℝ) : ℂ) := by
    rw [← k1321F_cast]
    rfl
  rw [hcast]
  have hre : ((-1 : ℂ) ^ i * ((k1321F q n (k1321Grid q i) : ℝ) : ℂ)).re
      = (-1 : ℝ) ^ i * k1321F q n (k1321Grid q i) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  exact k1321_grid_sign q hq0 hq1 n i hi
