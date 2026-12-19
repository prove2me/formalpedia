-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_30
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T06:35:34.416372+00:00
-- url     : https://prove2.me/submissions/6c63acfb-b01f-4236-b9a5-d641ea91f5c9

import Theorems.hex_94.hex_4c.Thm_PolynomialSampling137_OneThird_Supplement_lemma_28
import Definitions.hex_be.hex_29.Def_PolynomialSampling137_OneThird_Supplement_Circuits

noncomputable section
open Finset PolynomialSampling137.OneThird.Supplement
namespace Gap86

def Grid (u z : ℝ) : Prop := ∃ k : ℤ, z = k * u

lemma gridPower {i j : ℤ} (h : i ≤ j) : Grid (2 ^ i) (2 ^ j) := by
  refine ⟨(2 : ℤ) ^ (j-i).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    sub_add_cancel]

lemma Grid.pos {u z : ℝ} (h : Grid u z) (hu : 0 < u) (hz : 0 < z) : u ≤ z := by
  obtain ⟨k, rfl⟩ := h
  have hk : (0:ℝ) < k := pos_of_mul_pos_left hz hu.le
  have hk' : (0:ℤ) < k := by exact_mod_cast hk
  have h1 : (1:ℤ) ≤ k := by omega
  exact le_mul_of_one_le_left hu.le (by exact_mod_cast h1)

lemma gridGap (m : ℕ) {z : ℝ} (hz : Grid (1 / (4:ℝ)^m) z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  obtain ⟨k, rfl⟩ := hz
  have h4 : (4 : ℤ)^m % 3 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hk : 1 ≤ |3*k - (4:ℤ)^m| := Int.one_le_abs (by omega)
  have hr : (1:ℝ) ≤ |3 * (k:ℝ) - (4:ℝ)^m| := by exact_mod_cast hk
  apply (div_le_iff₀ (by positivity : 0 < 3*(4:ℝ)^m)).mpr
  rw [← abs_of_pos (by positivity : 0 < 3*(4:ℝ)^m), ← abs_mul]
  rw [show (k * (1 / (4:ℝ)^m) - 1 / 3) * (3 * (4:ℝ)^m) = 3 * k - (4:ℝ)^m by
    field_simp
    ]
  exact hr

lemma gridSum {l : ℕ} (σ j : Fin l → ℤ) {b : ℤ} (h : ∀ i, b ≤ j i) :
    Grid (2 ^ b) (∑ i, (σ i : ℝ) * 2 ^ j i) := by
  choose k hk using fun i => gridPower (h i)
  refine ⟨∑ i, σ i * k i, ?_⟩
  push_cast
  rw [sum_mul]
  simp_rw [hk, mul_assoc]

lemma empty {z : ℝ} (h : SignedDyadic 0 z) : z = 0 := by
  obtain ⟨l, σ, j, hl, _, rfl⟩ := h
  have : l = 0 := by omega
  subst l
  simp

lemma peel {m : ℕ} {z : ℝ} (h : SignedDyadic (m+1) z) (hz : z ≠ 0) :
    ∃ (b s : ℤ), (s = 1 ∨ s = -1) ∧ Grid (2^b) z ∧
      SignedDyadic m (z - (s:ℝ) * 2 ^ b) := by
  obtain ⟨l, σ, j, hl, hs, rfl⟩ := h
  cases l with
  | zero => simp at hz
  | succ l =>
    obtain ⟨i, _, hi⟩ := univ.exists_min_image j univ_nonempty
    refine ⟨j i, σ i, hs i, gridSum σ j (fun x => hi x (mem_univ x)),
      l, fun x => σ (i.succAbove x), fun x => j (i.succAbove x), by omega,
      fun x => hs _, ?_⟩
    rw [Fin.sum_univ_succAbove _ i, add_sub_cancel_left]

lemma pow4 (m : ℕ) : (2:ℝ) ^ (-(2 * (m:ℤ))) = 1 / (4:ℝ)^m := by
  rw [zpow_neg, one_div, show 2 * (m:ℤ) = ((2*m:ℕ):ℤ) by omega, zpow_natCast, pow_mul]
  norm_num

lemma gap (m : ℕ) (z : ℝ) (hz : SignedDyadic m z) :
    1 / (3 * (4:ℝ)^m) ≤ |z - 1/3| := by
  induction m generalizing z with
  | zero => rw [empty hz]; norm_num
  | succ m ih =>
    by_cases h0 : z = 0
    · exact gridGap _ ⟨0, by simp [h0]⟩
    obtain ⟨b,s,hs,⟨k,hk⟩,ht⟩ := peel hz h0
    rcases le_total (-(2 * ((m+1:ℕ):ℤ))) b with hb|hb
    · apply gridGap
      rw [← pow4]
      obtain ⟨r,hr⟩ := gridPower hb
      exact ⟨k*r, by rw [hk, hr, Int.cast_mul, mul_assoc]⟩
    have hu := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
    rw [pow4] at hu
    have hA : |(s:ℝ) * 2 ^ b| ≤ 1 / (4:ℝ)^(m+1) := by
      rcases hs with rfl|rfl <;> simpa [abs_of_pos (by positivity : (0:ℝ) < 2 ^ b)] using hu
    have hB := ih _ ht
    rw [sub_right_comm] at hB
    have hC := hB.trans (abs_sub _ _)
    have hD : 1 / (3 * (4:ℝ)^m) =
        1 / (3 * (4:ℝ)^(m+1)) + 1 / (4:ℝ)^(m+1) := by
      rw [pow_succ]
      field_simp
      ring
    linarith


open PolynomialSampling137.OneThird
lemma fixedGrid {p : ℝ} (hp : NonDyadic p) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, Grid (2 ^ (-(n:ℤ))) z → ε ≤ |z-p| := by
  let u := (2:ℝ) ^ (-(n:ℤ))
  have hu : 0 < u := by positivity
  let k := ⌊p/u⌋
  have hl : (k:ℝ) * u < p := by
    refine ((le_div_iff₀ hu).mp (Int.floor_le (p/u))).lt_of_ne ?_
    intro he
    apply hp
    refine ⟨k,n,?_⟩
    simpa [k,u,zpow_neg,div_eq_mul_inv] using he.symm
  have hr : p < ((k:ℝ)+1)*u := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one _)
  refine ⟨min (p-k*u) (((k:ℝ)+1)*u-p), lt_min (by linarith) (by linarith), ?_⟩
  rintro z ⟨j,rfl⟩
  change _ ≤ |(j:ℝ)*u - p|
  rcases le_or_gt j k with h|h
  · have h' := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast h) hu.le
    exact (min_le_left _ _).trans (by linarith [neg_le_abs ((j:ℝ)*u-p)])
  · have h' := mul_le_mul_of_nonneg_right
      (show (k:ℝ)+1 ≤ j by exact_mod_cast Int.add_one_le_iff.mpr h) hu.le
    exact (min_le_right _ _).trans (by linarith [le_abs_self ((j:ℝ)*u-p)])

lemma separate {p : ℝ} (hp : NonDyadic p) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, SignedDyadic m z → δ ≤ |z-p| := by
  induction m with
  | zero =>
    obtain ⟨ε,hε,he⟩ := fixedGrid hp 0
    exact ⟨ε,hε,fun z hz => he z ⟨0,by simp [empty hz]⟩⟩
  | succ m ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2:ℝ)⁻¹ < 1)
    obtain ⟨ε,hε,he⟩ := fixedGrid hp n
    refine ⟨min ε (δ/2),lt_min hε (half_pos hδ),fun z hz => ?_⟩
    by_cases h0 : z = 0
    · exact (min_le_left _ _).trans (he z ⟨0, by simp [h0]⟩)
    obtain ⟨b,s,hs,⟨k,hk⟩,ht⟩ := peel hz h0
    rcases le_total (-(n:ℤ)) b with hb|hb
    · obtain ⟨r,hr⟩ := gridPower hb
      exact (min_le_left _ _).trans (he z ⟨k*r, by rw [hk,hr,Int.cast_mul,mul_assoc]⟩)
    have hu := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hu
    have hA : |(s:ℝ) * 2 ^ b| ≤ δ/2 := by
      rcases hs with rfl|rfl <;> simpa [abs_of_pos (by positivity : (0:ℝ) < 2 ^ b)] using hu.trans hn.le
    have hB := h _ ht
    rw [sub_right_comm] at hB
    exact (min_le_right _ _).trans (by linarith [hB.trans (abs_sub _ _)])

end Gap86
open Gap86 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution :
    (∀ (q : ℕ) (p : ℝ), 0 < p → p < 1 → NonDyadic p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℕ) (f : Word s → ZMod 2),
        InCircuitClass q f → δ ≤ |acceptance f - p|) ∧
    (∀ (q s : ℕ) (f : Word s → ZMod 2), InCircuitClass q f →
      1 / (3 * (4 : ℝ) ^ (2 ^ q)) ≤ |acceptance f - 1/3|) := by
  constructor
  · intro q p _ _ hp
    obtain ⟨δ,hδ,h⟩ := separate hp (2^q)
    exact ⟨δ,hδ,fun s f hf => h _ (lemma_28 q f hf)⟩
  · exact fun q s f hf => gap _ _ (lemma_28 q f hf)

end
