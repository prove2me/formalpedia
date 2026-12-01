-- Prove2me | solution 1 for BOLDSelect.Balance.root_stability_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:45:03.472825+00:00
-- url     : https://prove2.me/submissions/69625186-8593-46f8-9ec7-88cbb74f4532

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma gau_toReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    (rateI Fam x u θ).toReal = (u - θ) ^ 2 / (2 * (s x : ℝ)) := by
  rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]

lemma gau_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateE Fam x u θ = ENNReal.ofReal ((u - θ) ^ 2 / (2 * (s x : ℝ))) := by
  unfold rateE
  rw [rateI_gaussian Fam s hs hFam, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]

lemma gau_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  have hv := gau_spos s hs x
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; exact gau_toReal Fam s hs hFam x v θ
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  field_simp
  push_cast
  ring

lemma gau_root {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    root Fam N θ x y = ((N x : ℝ) / s x * θ x + (N y : ℝ) / s y * θ y) /
      ((N x : ℝ) / s x + (N y : ℝ) / s y) := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  have hNx : (0 : ℝ) < N x := by exact_mod_cast hx
  have hNy : (0 : ℝ) < N y := by exact_mod_cast hy
  set A : ℝ := (N x : ℝ) / s x with hA
  set B : ℝ := (N y : ℝ) / s y with hB
  have hApos : 0 < A := div_pos hNx hvx
  have hBpos : 0 < B := div_pos hNy hvy
  have key : ∀ c : ℝ, (N x : ℝ) * rateD Fam x c (θ x) + (N y : ℝ) * rateD Fam y c (θ y) = 0 ↔
      c = (A * θ x + B * θ y) / (A + B) := by
    intro c
    rw [gau_rateD Fam s hs hFam, gau_rateD Fam s hs hFam]
    have e : (N x : ℝ) * ((c - θ x) / s x) + (N y : ℝ) * ((c - θ y) / s y)
        = A * (c - θ x) + B * (c - θ y) := by rw [hA, hB]; ring
    rw [e, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hmem : (A * θ x + B * θ y) / (A + B) ∈ Set.uIcc (θ x) (θ y) := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [Set.uIcc_of_le h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [Set.uIcc_of_ge h]
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hex : ∃ u ∈ Set.uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
    ⟨_, hmem, (key _).2 rfl⟩
  unfold root
  rw [dif_pos hex]
  exact (key _).1 hex.choose_spec.2



lemma wavg_stability (A B A' B' p q p' q' : ℝ) (hA : 0 < A) (hB : 0 < B) (hAA : A ≤ A') (hBB : B ≤ B') :
    |(A' * p' + B' * q') / (A' + B') - (A * p + B * q) / (A + B)| ≤
      max |p' - p| |q' - q| + ((A' - A) + (B' - B)) / (A + B) * |p - q| := by
  have hA' : 0 < A' := lt_of_lt_of_le hA hAA
  have hB' : 0 < B' := lt_of_lt_of_le hB hBB
  have hS : 0 < A + B := by positivity
  have hS' : 0 < A' + B' := by positivity
  have e1 : (A' * p' + B' * q') / (A' + B') - (A' * p + B' * q) / (A' + B') =
      A' / (A' + B') * (p' - p) + B' / (A' + B') * (q' - q) := by
    field_simp; ring
  have e2 : (A' * p + B' * q) / (A' + B') - (A * p + B * q) / (A + B) =
      ((A' - A) * B - A * (B' - B)) / ((A' + B') * (A + B)) * (p - q) := by
    field_simp; ring
  have b1 : |A' / (A' + B') * (p' - p) + B' / (A' + B') * (q' - q)| ≤ max |p' - p| |q' - q| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A' / (A' + B')),
      abs_of_pos (by positivity : 0 < B' / (A' + B'))]
    have h1 := le_max_left |p' - p| |q' - q|
    have h2 := le_max_right |p' - p| |q' - q|
    have hsum : A' / (A' + B') + B' / (A' + B') = 1 := by field_simp
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ A' / (A' + B'))
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ B' / (A' + B'))
    have hm : A' / (A' + B') * max |p' - p| |q' - q| + B' / (A' + B') * max |p' - p| |q' - q| =
        max |p' - p| |q' - q| := by rw [← add_mul, hsum, one_mul]
    linarith
  have b2 : |((A' - A) * B - A * (B' - B)) / ((A' + B') * (A + B))| ≤ ((A' - A) + (B' - B)) / (A + B) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (A' + B') * (A + B))]
    rw [div_le_div_iff₀ (by positivity) hS]
    have hnum : |(A' - A) * B - A * (B' - B)| ≤ (A' - A) * B + A * (B' - B) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hAA) hB.le),
        abs_of_nonneg (mul_nonneg hA.le (sub_nonneg.2 hBB))]
    have : ((A' - A) * B + A * (B' - B)) * (A + B) ≤ ((A' - A) + (B' - B)) * ((A' + B') * (A + B)) := by
      have i1 : (A' - A) * B ≤ (A' - A) * (A' + B') :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hAA)
      have i2 : A * (B' - B) ≤ (A' + B') * (B' - B) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hBB)
      have i3 : (A' - A) * B + A * (B' - B) ≤ ((A' - A) + (B' - B)) * (A' + B') := by nlinarith
      have := mul_le_mul_of_nonneg_right i3 hS.le
      nlinarith
    nlinarith [abs_nonneg ((A' - A) * B - A * (B' - B))]
  calc |(A' * p' + B' * q') / (A' + B') - (A * p + B * q) / (A + B)|
      = |(A' / (A' + B') * (p' - p) + B' / (A' + B') * (q' - q)) +
          ((A' - A) * B - A * (B' - B)) / ((A' + B') * (A + B)) * (p - q)| := by
        rw [← e1, ← e2]; ring_nf
    _ ≤ |A' / (A' + B') * (p' - p) + B' / (A' + B') * (q' - q)| +
          |((A' - A) * B - A * (B' - B)) / ((A' + B') * (A + B)) * (p - q)| := abs_add_le _ _
    _ ≤ max |p' - p| |q' - q| + ((A' - A) + (B' - B)) / (A + B) * |p - q| := by
        rw [abs_mul]
        exact add_le_add b1 (mul_le_mul_of_nonneg_right b2 (abs_nonneg _))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |root Fam N' θ' x y - root Fam N θ x y| ≤ max |θ' x - θ x| |θ' y - θ y| +
      (((N' x : ℝ) - N x) / s x + ((N' y : ℝ) - N y) / s y) /
        ((N x : ℝ) / s x + (N y : ℝ) / s y) * |θ x - θ y| := by
  have hvx := gau_spos s hs x
  have hvy := gau_spos s hs y
  rw [gau_root Fam s hs hFam N' θ' x y (lt_of_lt_of_le hx hNx) (lt_of_lt_of_le hy hNy),
    gau_root Fam s hs hFam N θ x y hx hy]
  have hNx' : (N x : ℝ) ≤ N' x := by exact_mod_cast hNx
  have hNy' : (N y : ℝ) ≤ N' y := by exact_mod_cast hNy
  have h := wavg_stability ((N x : ℝ) / s x) ((N y : ℝ) / s y) ((N' x : ℝ) / s x) ((N' y : ℝ) / s y)
    (θ x) (θ y) (θ' x) (θ' y) (div_pos (by exact_mod_cast hx) hvx) (div_pos (by exact_mod_cast hy) hvy)
    (div_le_div_of_nonneg_right hNx' hvx.le) (div_le_div_of_nonneg_right hNy' hvy.le)
  rw [← sub_div, ← sub_div] at h
  exact h
