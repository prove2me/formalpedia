-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_13_2_1_complete
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T11:19:09.727127+00:00
-- url     : https://prove2.me/submissions/20dc001e-15b7-4b84-a283-aa1dfb8a2185

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Definitions.hex_5e.hex_3a.Def_RamanujanLostNotebook_PartI_ch13_ch13KRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_13_2_1_complete`

Title: The grid exhausts the polynomial zeros.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Corollary 13.2.1, p. 288.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
private noncomputable def rnote13G (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => rnote13G q n j + q ^ (j + 1) * rnote13G q n (j + 1)

private theorem rnote13G_cast (q : ℝ) (n j : ℕ) :
    (rnote13G q n j : ℂ) = ch13Gaussian (q : ℂ) n j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [rnote13G, ch13Gaussian]
  | succ n ih =>
    cases j <;> simp [rnote13G, ch13Gaussian, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, ih]

private theorem rnote13G_bounds (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) :
    0 ≤ rnote13G q n j ∧ rnote13G q n j ≤ (3 - q ^ j) / 2 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => norm_num [rnote13G]
    | succ j =>
      have hp : q ^ (j + 1) ≤ 1 := by
        simpa using (pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith)
          (Nat.zero_le (j + 1)))
      simp only [rnote13G]
      exact ⟨le_rfl, by linarith⟩
  | succ n ih =>
    cases j with
    | zero => norm_num [rnote13G]
    | succ j =>
      obtain ⟨h0, h1⟩ := ih j
      obtain ⟨h2, h3⟩ := ih (j + 1)
      have hp : 0 ≤ q ^ (j + 1) := pow_nonneg hq.le _
      have hu : rnote13G q n (j + 1) ≤ (3 / 2 : ℝ) := by linarith
      have hb := mul_le_mul_of_nonneg_left hu hp
      have hc : 0 ≤ q ^ j * (1 - 4 * q) :=
        mul_nonneg (pow_nonneg hq.le _) (by linarith)
      simp only [rnote13G]
      constructor
      · exact add_nonneg h0 (mul_nonneg hp h2)
      · rw [pow_succ q j] at hb ⊢
        nlinarith only [h1, hb, hc]

private theorem rnote13G_one_le (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) (hj : j ≤ n) : 1 ≤ rnote13G q n j := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [rnote13G]
  | succ n ih =>
    cases j with
    | zero => simp [rnote13G]
    | succ j =>
      have ha := ih j (by omega)
      have hb := (rnote13G_bounds q hq hq1 n (j + 1)).1
      simp only [rnote13G]
      linarith [mul_nonneg (pow_nonneg hq.le (j + 1)) hb]

private noncomputable def rnote13F (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), rnote13G q n j * q ^ (j * j + j) * x ^ j

private theorem rnote13F_cast (q : ℝ) (n : ℕ) (x : ℝ) :
    (rnote13F q n x : ℂ) = ch13K (q : ℂ) n (x : ℂ) := by
  simp only [rnote13F, ch13K, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, rnote13G_cast]

private noncomputable def rnote13Grid (q : ℝ) (i : ℕ) : ℝ :=
  -(q ^ (2 * i + 1))⁻¹

private theorem rnote13Grid_anti (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4) :
    StrictAnti (rnote13Grid q) := by
  intro a b hab
  have hpow : q ^ (2 * b + 1) < q ^ (2 * a + 1) :=
    pow_lt_pow_right_of_lt_one₀ hq (by linarith) (by omega)
  unfold rnote13Grid
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq _) (pow_pos hq _)).2 hpow)

private theorem rnote13_exp (i j : ℕ) :
    i * i + (j * j + j) =
      (2 * i + 1) * j + ((j - i) ^ 2 + (i - j) ^ 2) := by
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i + k - i = k by omega, show i - (i + k) = 0 by omega]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j + k - j = k by omega, show j - (j + k) = 0 by omega]
    ring

private theorem rnote13_normalize (q : ℝ) (hq : 0 < q) (i j : ℕ) :
    q ^ (i * i) * (q ^ (j * j + j) * rnote13Grid q i ^ j) =
      (-1 : ℝ) ^ j * q ^ ((j - i) ^ 2 + (i - j) ^ 2) := by
  unfold rnote13Grid
  rw [show -(q ^ (2 * i + 1))⁻¹ = (-1 : ℝ) * (q ^ (2 * i + 1))⁻¹ by ring,
    mul_pow, inv_pow, ← pow_mul]
  calc
    _ = (-1 : ℝ) ^ j * (q ^ (i * i) * q ^ (j * j + j)) *
          (q ^ ((2 * i + 1) * j))⁻¹ := by ring
    _ = _ := by
      rw [← pow_add, rnote13_exp i j,
        pow_add q ((2 * i + 1) * j) ((j - i) ^ 2 + (i - j) ^ 2)]
      field_simp [ne_of_gt hq]

private noncomputable def rnote13T (q : ℝ) (n i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + j) * rnote13G q n j * q ^ ((j - i) ^ 2 + (i - j) ^ 2)

private theorem rnote13T_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n i j d : ℕ) (hd : d ≤ (j - i) ^ 2 + (i - j) ^ 2) :
    -((3 / 2 : ℝ) * q ^ d) ≤ rnote13T q n i j := by
  obtain ⟨hg0, hg1⟩ := rnote13G_bounds q hq hq1 n j
  have hgu : rnote13G q n j ≤ (3 / 2 : ℝ) := by
    linarith [pow_nonneg hq.le j]
  have hpow : q ^ ((j - i) ^ 2 + (i - j) ^ 2) ≤ q ^ d :=
    pow_le_pow_of_le_one hq.le (by linarith) hd
  have habs : |rnote13T q n i j| =
      rnote13G q n j * q ^ ((j - i) ^ 2 + (i - j) ^ 2) := by
    simp [rnote13T, abs_mul, abs_pow, abs_of_nonneg hq.le, abs_of_nonneg hg0]
  have hb : |rnote13T q n i j| ≤ (3 / 2 : ℝ) * q ^ d := by
    rw [habs]
    exact mul_le_mul hgu hpow (pow_nonneg hq.le _) (by norm_num)
  exact (abs_le.mp hb).1

private theorem rnote13_square_ge (k : ℕ) : k ≤ k ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    calc
      k + 1 = (k + 1) * 1 := by simp
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 1) ^ 2 := by rw [pow_two]

private theorem rnote13_tail (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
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

private theorem rnote13_grid_sign (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n i : ℕ) (hi : i ≤ n) :
    0 < (-1 : ℝ) ^ i * rnote13F q n (rnote13Grid q i) := by
  let B : ℝ := (3 / 2 : ℝ) * q / (1 - q)
  have hB : B < 1 / 2 := by
    dsimp [B]
    apply (div_lt_iff₀ (show 0 < 1 - q by linarith)).2
    linarith
  have hleft : -B ≤ ∑ j ∈ Finset.range i, rnote13T q n i j := by
    rw [← Finset.sum_range_reflect (rnote13T q n i) i]
    calc
      -B ≤ -(∑ j ∈ Finset.range i, (3 / 2 : ℝ) * q ^ (j + 1)) :=
        neg_le_neg (rnote13_tail q hq hq1 i)
      _ = ∑ j ∈ Finset.range i, -((3 / 2 : ℝ) * q ^ (j + 1)) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        apply rnote13T_lower q hq hq1
        have hd : i - (i - 1 - j) = j + 1 := by omega
        rw [hd]
        have hh := rnote13_square_ge (j + 1)
        omega
  have hright : -B ≤ ∑ j ∈ Finset.range (n - i), rnote13T q n i (i + 1 + j) := by
    calc
      -B ≤ -(∑ j ∈ Finset.range (n - i), (3 / 2 : ℝ) * q ^ (j + 1)) :=
        neg_le_neg (rnote13_tail q hq hq1 (n - i))
      _ = ∑ j ∈ Finset.range (n - i), -((3 / 2 : ℝ) * q ^ (j + 1)) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        apply rnote13T_lower q hq hq1
        have hd : i + 1 + j - i = j + 1 := by omega
        rw [hd]
        have hh := rnote13_square_ge (j + 1)
        omega
  have hcenter : rnote13T q n i i = rnote13G q n i := by
    have hs : (-1 : ℝ) ^ (i + i) = 1 := by
      rw [pow_add, ← mul_pow]
      norm_num
    simp [rnote13T, hs]
  have hsplit : (∑ j ∈ Finset.range (n + 1), rnote13T q n i j) =
      (∑ j ∈ Finset.range i, rnote13T q n i j) + rnote13T q n i i +
        (∑ j ∈ Finset.range (n - i), rnote13T q n i (i + 1 + j)) := by
    have hn : n + 1 = (i + 1) + (n - i) := by omega
    rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
  have he : (-1 : ℝ) ^ i * q ^ (i * i) * rnote13F q n (rnote13Grid q i) =
      ∑ j ∈ Finset.range (n + 1), rnote13T q n i j := by
    unfold rnote13F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold rnote13T
    rw [pow_add (-1 : ℝ) i j]
    calc
      _ = ((-1 : ℝ) ^ i * rnote13G q n j) *
          (q ^ (i * i) * (q ^ (j * j + j) * rnote13Grid q i ^ j)) := by ring
      _ = _ := by
        rw [rnote13_normalize q hq i j]
        ring
  have hp : 0 < (-1 : ℝ) ^ i * q ^ (i * i) * rnote13F q n (rnote13Grid q i) := by
    rw [he, hsplit, hcenter]
    linarith [rnote13G_one_le q hq hq1 n i hi]
  have hp' : 0 < q ^ (i * i) * ((-1 : ℝ) ^ i * rnote13F q n (rnote13Grid q i)) := by
    convert hp using 1 <;> ring
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (pow_pos hq _).le h)) hp'

private theorem rnote13_exists (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) (hj : j < n) :
    ∃ x : ℝ, rnote13Grid q (j + 1) < x ∧ x < rnote13Grid q j ∧
      ch13K (q : ℂ) n (x : ℂ) = 0 := by
  let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (j + 1) * rnote13F q n x
  have hc : Continuous f := by
    unfold f rnote13F
    fun_prop
  have ha : 0 < f (rnote13Grid q (j + 1)) :=
    rnote13_grid_sign q hq hq1 n (j + 1) (by omega)
  have hb : f (rnote13Grid q j) < 0 := by
    change (-1 : ℝ) ^ (j + 1) * rnote13F q n (rnote13Grid q j) < 0
    rw [pow_succ]
    linarith [rnote13_grid_sign q hq hq1 n j (by omega)]
  have hab : rnote13Grid q (j + 1) < rnote13Grid q j :=
    rnote13Grid_anti q hq hq1 (Nat.lt_succ_self j)
  have hm : (0 : ℝ) ∈ Set.Ioo (f (rnote13Grid q j)) (f (rnote13Grid q (j + 1))) :=
    ⟨hb, ha⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hab.le hc.continuousOn hm
  change (-1 : ℝ) ^ (j + 1) * rnote13F q n x = 0 at hfx
  have hz : rnote13F q n x = 0 :=
    (mul_eq_zero.mp hfx).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨x, hx.1, hx.2, ?_⟩
  rw [← rnote13F_cast, hz]
  simp

private theorem rnote13_selected (q : ℝ) (hq : 0 < q) (hq1 : q < 1 / 4)
    (n j : ℕ) (hj : j < n) :
    rnote13Grid q (j + 1) < ch13KRoot q n (j + 1) ∧
      ch13KRoot q n (j + 1) < rnote13Grid q j ∧
      ch13K (q : ℂ) n (ch13KRoot q n (j + 1) : ℂ) = 0 := by
  classical
  have he := rnote13_exists q hq hq1 n j hj
  have hr : ch13KRoot q n (j + 1) =
      ch13RootIn (ch13K (q : ℂ) n) (rnote13Grid q (j + 1)) (rnote13Grid q j) := by
    simp only [ch13KRoot, rnote13Grid, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  rw [hr, ch13RootIn, dif_pos he]
  exact Classical.choose_spec he

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n : ℕ) :
    (∀ z : ℂ, ch13K (q : ℂ) n z = 0 ↔
      ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ z = (ch13KRoot q n i : ℂ)) ∧
    (∀ i : ℕ, 0 < i → i ≤ n → deriv (ch13K (q : ℂ) n) (ch13KRoot q n i : ℂ) ≠ 0) := by
  classical
  let p : Polynomial ℂ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.monomial j (ch13Gaussian (q : ℂ) n j * (q : ℂ) ^ (j * j + j))
  have heval (z : ℂ) : p.eval z = ch13K (q : ℂ) n z := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ch13K]
  have hp : p ≠ 0 := by
    intro hp0
    have hz : ch13K (q : ℂ) n (rnote13Grid q 0 : ℂ) = 0 := by
      rw [← heval, hp0]
      simp
    have hz' : rnote13F q n (rnote13Grid q 0) = 0 :=
      Complex.ofReal_eq_zero.mp ((rnote13F_cast q n (rnote13Grid q 0)).trans hz)
    have hs := rnote13_grid_sign q hq0 hq1 n 0 (Nat.zero_le n)
    simp [hz'] at hs
  have hdeg : p.natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    simp only [p, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Polynomial.coeff_monomial]
    simp [show j ≠ m by omega]
  let r : ℕ → ℂ := fun j => (ch13KRoot q n (j + 1) : ℂ)
  let S : Finset ℂ := (Finset.range n).image r
  have horder (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
      ch13KRoot q n (b + 1) < ch13KRoot q n (a + 1) := by
    have ha' := rnote13_selected q hq0 hq1 n a ha
    have hb' := rnote13_selected q hq0 hq1 n b hb
    have hm : rnote13Grid q b ≤ rnote13Grid q (a + 1) :=
      (rnote13Grid_anti q hq0 hq1).antitone (by omega)
    exact hb'.2.1.trans (hm.trans_lt ha'.1)
  have hinj : Set.InjOn r (↑(Finset.range n) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    have he : ch13KRoot q n (a + 1) = ch13KRoot q n (b + 1) :=
      Complex.ofReal_injective hab
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((ne_of_lt (horder a b ha' hb' h)) he.symm)
    · exact h
    · exact False.elim ((ne_of_lt (horder b a hb' ha' h)) he)
  have hcard : S.card = n := by
    change ((Finset.range n).image r).card = n
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hS : ∀ z ∈ S, p.eval z = 0 := by
    intro z hz
    change z ∈ (Finset.range n).image r at hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [heval]
    exact (rnote13_selected q hq0 hq1 n j (Finset.mem_range.mp hj)).2.2
  have hroots : p.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS (by rw [hcard]; exact hdeg) hp
  have hnodup : p.roots.Nodup := by
    rw [hroots]
    exact S.nodup
  have heqfun : ch13K (q : ℂ) n = fun z => p.eval z :=
    funext fun z => (heval z).symm
  constructor
  · intro z
    constructor
    · intro hz
      have hz' : z ∈ p.roots := (Polynomial.mem_roots hp).2 (by
        change p.eval z = 0
        rwa [heval])
      rw [hroots] at hz'
      have hzS : z ∈ S := by simpa using hz'
      change z ∈ (Finset.range n).image r at hzS
      obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hzS
      have hj' := Finset.mem_range.mp hj
      exact ⟨j + 1, by omega, by omega, hjz.symm⟩
    · rintro ⟨i, hi, hin, rfl⟩
      have h := (rnote13_selected q hq0 hq1 n (i - 1) (by omega)).2.2
      simpa only [show i - 1 + 1 = i by omega] using h
  · intro i hi hin
    let x : ℂ := (ch13KRoot q n i : ℂ)
    change deriv (ch13K (q : ℂ) n) x ≠ 0
    have hx : p.IsRoot x := by
      change p.eval x = 0
      rw [heval]
      have h := (rnote13_selected q hq0 hq1 n (i - 1) (by omega)).2.2
      simpa only [x, show i - 1 + 1 = i by omega] using h
    have hm : p.rootMultiplicity x ≤ 1 := by
      rw [← Polynomial.count_roots]
      exact (Multiset.nodup_iff_count_le_one.mp hnodup) x
    rw [heqfun, Polynomial.deriv]
    intro hd
    have hd' : (Polynomial.derivative p).IsRoot x := hd
    have hgt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hx, hd'⟩
    omega
