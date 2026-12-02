-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:28.891261+00:00
-- url     : https://prove2.me/submissions/43d92f08-8d2e-4e1d-bb4e-bbe216f17018

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_b5.hex_4b.Thm_GIGnBounds_Tail_lemma_11_shift
import Theorems.hex_b8.hex_16.Thm_GIGnBounds_Tail_lemma_12
import Theorems.hex_25.hex_3e.Thm_GIGnBounds_Tail_lemma_13_shift

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace L4Aux

/-- `N_{e,i}(0) = 0` almost surely: the first renewal interval is positive and the later ones are
nonnegative almost surely. -/
lemma Ne_zero_ae {n : ℕ} {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) : ∀ᵐ ω ∂P, ∀ i, F.Ne i ω 0 = 0 := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, 0 < F.srv i none ω := by
    intro i
    rw [ae_iff]
    have hm := F.measurable_srv i none
    have : {ω | ¬ 0 < F.srv i none ω} = F.srv i none ⁻¹' Set.Iic 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iic, F.law_srv_none i]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have h2 : ∀ i j, ∀ᵐ ω ∂P, 0 ≤ F.srv i (some j) ω := by
    intro i j
    rw [ae_iff]
    have hm := F.measurable_srv i (some j)
    have : {ω | ¬ 0 ≤ F.srv i (some j) ω} = F.srv i (some j) ⁻¹' Set.Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iio, F.law_srv_some i j]
    exact hS.nonneg
  have h1' : ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω := ae_all_iff.mpr h1
  have h2' : ∀ᵐ ω ∂P, ∀ i j, 0 ≤ F.srv i (some j) ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h2 i
  filter_upwards [h1', h2'] with ω hω1 hω2 i
  unfold ServiceFamily.Ne eqCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨k, hk⟩
  have : 0 ≤ ∑ j ∈ Finset.range k, F.srv i (some j) ω :=
    Finset.sum_nonneg (fun j _ => hω2 i j)
  have := hω1 i
  linarith

end L4Aux
end GIGnBounds.Tail

open GIGnBounds.Tail

theorem solution (n : ℕ) (hn : 1 ≤ n) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (C₁ C₂ r₁ r₂ s : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hr₁s : s < r₁) (hs : 1 < s) (hr₂ : 2 < r₂)
    (hi : ∀ t : ℝ, 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₁) ∂P ≤ ENNReal.ofReal (C₁ * (n : ℝ) ^ (r₁ / 2) * t ^ s))
    (hii : ∀ t : ℝ, 2 / (n : ℝ) ≤ t → t ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₂) ∂P ≤ ENNReal.ofReal (C₂ * ((n : ℝ) * t) ^ (r₂ / 2)))
    (ν x : ℝ) (hν : 0 < ν) (hx : 8 ≤ x) :
    P.real {ω | (x : EReal) ≤ supFrom (fun t => n * t - ∑ i, (F.Ne i ω t : ℝ) - ν * t)} ≤
      36 / 10 * (1 + 1 / (r₁ - s)) *
        ((16 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) * ν ^ (-s) * x ^ (-(r₁ - s)) +
          (23 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2) *
            (x * ν) ^ (-(r₂ / 2))) := by
  set φ : Ω → ℝ → ℝ := fun ω t => (n : ℝ) * t - ∑ i, (F.Ne i ω t : ℝ) with hφ
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set Q₁ := 2 * (r₁ + 1) / (s - 1) with hQ₁
  set Q₂ := 57 / 10 * (r₂ + 1) / (r₂ / 2 - 1) with hQ₂
  have hQ₁0 : 0 < Q₁ := div_pos (by linarith) (by linarith)
  have hQ₂0 : 0 < Q₂ := div_pos (by linarith) (by linarith)
  set H₁ := 9 / 4 * 2 ^ s * Q₁ ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) with hH₁
  set H₂ := 8 / 10 * Q₂ ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2) with hH₂
  have hH₁0 : 0 < H₁ := by positivity
  have hH₂0 : 0 < H₂ := by positivity
  have hφ0 : ∀ᵐ ω ∂P, φ ω 0 = 0 := by
    filter_upwards [L4Aux.Ne_zero_ae hS F] with ω hω
    simp [hφ, hω]
  have hi' : ∀ m : ℕ, 1 ≤ m → ∀ y : ℝ, 4 ≤ y → 0 < y →
      P.real {ω | ∃ j ∈ Finset.range (m + 1), y ≤ φ ω j} ≤ H₁ * (m : ℝ) ^ s * y ^ (-r₁) := by
    intro m hm y _ hy
    have hsub : {ω | ∃ j ∈ Finset.range (m + 1), y ≤ φ ω j} ⊆
        {ω | ∃ j ∈ Finset.Icc 1 m, y ≤ |(n : ℝ) * j - ∑ i, (F.Ne i ω j : ℝ)|} := by
      rintro ω ⟨j, hj, hyj⟩
      rw [Finset.mem_range] at hj
      refine ⟨j, ?_, le_trans hyj (le_abs_self _)⟩
      rw [Finset.mem_Icc]
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · exfalso
        subst h
        simp only [hφ, Nat.cast_zero, mul_zero, zero_sub] at hyj
        have : 0 ≤ ∑ i, (F.Ne i ω 0 : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
        linarith
      · exact h
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (lemma_12 n hn μS hS hS1 Ω P F C₁ r₁ s hC₁ hs hr₁s.le hi m y hy).trans (le_of_eq ?_)
    simp only [hH₁, hQ₁]
  have hii' : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ y : ℝ, 4 ≤ y → 0 < y →
      P.real {ω | (y : EReal) ≤ supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * y ^ (-r₂) := by
    intro j t₀ ht₀ ht₀1 y hy4 _
    have hfun : ∀ ω, (fun u => φ ω (j + u) - φ ω j) = (fun u => (n : ℝ) * u -
        (∑ i, (F.Ne i ω (j + u) : ℝ) - ∑ i, (F.Ne i ω j : ℝ))) := by
      intro ω; funext u; simp only [hφ]; ring
    simp only [hfun]
    refine (lemma_13_shift n hn μS hS hS1 Ω P F C₂ r₂ hC₂ hr₂ hii j (Nat.cast_nonneg _) t₀ ht₀.le
      ht₀1 y hy4).trans (le_of_eq ?_)
    simp only [hH₂, hQ₂]
    rw [Real.mul_rpow hn0.le ht₀.le]; ring
  have key := lemma_11_shift P φ hφ0 H₁ H₂ s r₁ r₂ 4 hH₁0 hH₂0 hs hr₁s hr₂ (by norm_num) hi' hii' ν hν
    x (by linarith) (by linarith)
  have hev : {ω | (x : EReal) ≤ supFrom (fun t => n * t - ∑ i, (F.Ne i ω t : ℝ) - ν * t)} =
      {ω | (x : EReal) ≤ supFrom (fun t => φ ω t - ν * t)} := rfl
  rw [hev]
  refine key.trans ?_
  -- constants
  have hc : 0 ≤ 1 + 1 / (r₁ - s) := by
    have : 0 < 1 / (r₁ - s) := by apply div_pos one_pos; linarith
    linarith
  set A := x ^ (-(r₁ - s)) * ν ^ (-s) with hA
  set B := (x * ν) ^ (-(r₂ / 2)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have e1 : (16 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) = 8 ^ (r₁ + 1) * Q₁ ^ (r₁ + 1) := by
    rw [← Real.mul_rpow (by norm_num) hQ₁0.le, hQ₁]; congr 1; ring
  have e2 : (23 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) = (230 / 57) ^ (r₂ + 1) * Q₂ ^ (r₂ + 1) := by
    rw [← Real.mul_rpow (by norm_num) hQ₂0.le, hQ₂]; congr 1; ring
  have k1 : 27 * (2:ℝ) ^ s * 4 ^ r₁ ≤ 36 / 10 * 8 ^ (r₁ + 1) := by
    have : (2:ℝ) ^ s ≤ 2 ^ r₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr₁s.le
    have h8 : (8:ℝ) ^ (r₁ + 1) = 8 * (2 ^ r₁ * 4 ^ r₁) := by
      rw [Real.rpow_add_one (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      ring
    rw [h8]
    have h4 : (0:ℝ) ≤ 4 ^ r₁ := by positivity
    have h24 : (0:ℝ) ≤ 2 ^ r₁ * 4 ^ r₁ := by positivity
    have := mul_le_mul_of_nonneg_right this h4
    nlinarith
  have k2 : 96 / 10 * (4:ℝ) ^ r₂ ≤ 36 / 10 * (230 / 57) ^ (r₂ + 1) := by
    have : (4:ℝ) ^ r₂ ≤ (230 / 57) ^ r₂ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
    rw [Real.rpow_add_one (by norm_num)]
    have : (0:ℝ) ≤ 4 ^ r₂ := by positivity
    linarith
  have f1 : 12 * (H₁ * 4 ^ r₁) ≤ 36 / 10 * ((16 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2)) := by
    rw [e1, hH₁]
    have h0 : 0 ≤ Q₁ ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) := by positivity
    have := mul_le_mul_of_nonneg_right k1 h0
    calc 12 * (9 / 4 * 2 ^ s * Q₁ ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) * 4 ^ r₁)
        = 27 * (2:ℝ) ^ s * 4 ^ r₁ * (Q₁ ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2)) := by ring
      _ ≤ 36 / 10 * 8 ^ (r₁ + 1) * (Q₁ ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2)) := this
      _ = _ := by ring
  have f2 : 12 * (H₂ * 4 ^ r₂) ≤ 36 / 10 * ((23 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2)) := by
    rw [e2, hH₂]
    have h0 : 0 ≤ Q₂ ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2) := by positivity
    have := mul_le_mul_of_nonneg_right k2 h0
    calc 12 * (8 / 10 * Q₂ ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2) * 4 ^ r₂)
        = 96 / 10 * (4:ℝ) ^ r₂ * (Q₂ ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2)) := by ring
      _ ≤ 36 / 10 * (230 / 57) ^ (r₂ + 1) * (Q₂ ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2)) := this
      _ = _ := by ring
  have lhs : 12 * (1 + 1 / (r₁ - s)) * (H₁ * 4 ^ r₁ * x ^ (-(r₁ - s)) * ν ^ (-s) +
      H₂ * 4 ^ r₂ * (x * ν) ^ (-(r₂ / 2))) =
      (1 + 1 / (r₁ - s)) * (12 * (H₁ * 4 ^ r₁) * A + 12 * (H₂ * 4 ^ r₂) * B) := by
    rw [hA, hB]; ring
  have rhs : 36 / 10 * (1 + 1 / (r₁ - s)) *
        ((16 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) * ν ^ (-s) * x ^ (-(r₁ - s)) +
          (23 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2) * (x * ν) ^ (-(r₂ / 2))) =
      (1 + 1 / (r₁ - s)) * (36 / 10 * ((16 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2)) * A +
        36 / 10 * ((23 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * (n : ℝ) ^ (r₂ / 2)) * B) := by
    rw [hA, hB]; ring
  rw [lhs, rhs]
  apply mul_le_mul_of_nonneg_left _ hc
  have := mul_le_mul_of_nonneg_right f1 hA0
  have := mul_le_mul_of_nonneg_right f2 hB0
  linarith
