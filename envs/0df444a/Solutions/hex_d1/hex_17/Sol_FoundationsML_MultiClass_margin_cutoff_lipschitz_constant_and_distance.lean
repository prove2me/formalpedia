-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_cutoff_lipschitz_constant_and_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:28:30.419016+00:00
-- url     : https://prove2.me/submissions/94922038-3dca-4540-a775-7e7ecfc40e8e

import Mathlib

namespace KPLPAux

lemma clamp_lip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := abs_max_sub_max_le_max (0:ℝ) (min 1 a) 0 (min 1 b)
  have h2 := abs_min_sub_min_le_max (1:ℝ) a 1 b
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg (min 1 a - min 1 b))] at h1
  rw [max_eq_right (abs_nonneg (a - b))] at h2
  exact h1.trans h2

lemma clamp_mem (a : ℝ) : max 0 (min 1 a) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- the ramp from 1 (at `p`) down to 0 (at `q`), `p < q` -/
lemma ramp_props (p q : ℝ) (hpq : p < q) (φ : ℝ → ℝ)
    (hφ : ∀ u, φ u = max 0 (min 1 ((q - u) / (q - p)))) :
    (∀ u, φ u ∈ Set.Icc (0:ℝ) 1) ∧ (∀ u, u ≤ p → φ u = 1) ∧ (∀ u, q ≤ u → φ u = 0) ∧
      (∀ x y, |φ x - φ y| ≤ (q - p)⁻¹ * |x - y|) := by
  have hw : 0 < q - p := sub_pos.2 hpq
  refine ⟨fun u => hφ u ▸ clamp_mem _, fun u hu => ?_, fun u hu => ?_, fun x y => ?_⟩
  · rw [hφ, min_eq_left, max_eq_right zero_le_one]
    rw [le_div_iff₀ hw]; linarith
  · rw [hφ, max_eq_left]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
  · rw [hφ, hφ]
    refine (clamp_lip _ _).trans (le_of_eq ?_)
    rw [← sub_div, abs_div, abs_of_pos hw, show q - x - (q - y) = -(x - y) by ring, abs_neg]
    field_simp

end KPLPAux

open KPLPAux

theorem solution (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (γ d dh : ℕ → ℝ) (hγ : ∀ i, γ i = Real.sqrt (ε / r i))
    (hd : ∀ i, d i = δ * (1 - ∑ j ∈ Finset.range i, γ j))
    (hdh : ∀ i, dh i = (d i + d (i + 1)) / 2) (k : ℕ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ u, φ u = max 0 (min 1 ((d k - u) / (d k - dh k))))
    (hφ' : ∀ u, φ' u = max 0 (min 1 ((dh k - u) / (dh k - d (k + 1))))) :
    (∀ u, φ u ∈ Set.Icc (0:ℝ) 1) ∧ (∀ u, u ≤ dh k → φ u = 1) ∧ (∀ u, d k ≤ u → φ u = 0) ∧
    (∀ u, φ' u ∈ Set.Icc (0:ℝ) 1) ∧ (∀ u, u ≤ d (k + 1) → φ' u = 1) ∧
      (∀ u, dh k ≤ u → φ' u = 0) ∧
    (d k - dh k = δ * γ k / 2) ∧ (dh k - d (k + 1) = δ * γ k / 2) ∧
    (∀ x y, |φ x - φ y| ≤ 2 / δ * Real.sqrt (r k / ε) * |x - y|) ∧
    (∀ x y, |φ' x - φ' y| ≤ 2 / δ * Real.sqrt (r k / ε) * |x - y|) ∧
    (∀ (n : ℕ) (x y : Fin n → ℝ),
      (1 / (n : ℝ)) * ∑ j, (φ (x j) - φ (y j)) ^ 2 ≤
        (2 / δ * Real.sqrt (r k / ε)) ^ 2 * ((1 / (n : ℝ)) * ∑ j, (x j - y j) ^ 2)) := by
  have hgpos : 0 < γ k := by rw [hγ]; exact Real.sqrt_pos.2 (div_pos hε (hr k))
  have hstep : d k - d (k + 1) = δ * γ k := by
    rw [hd, hd, Finset.sum_range_succ]; ring
  have e1 : d k - dh k = δ * γ k / 2 := by rw [hdh]; linarith
  have e2 : dh k - d (k + 1) = δ * γ k / 2 := by rw [hdh]; linarith
  have hw : 0 < δ * γ k / 2 := by positivity
  have hL : (δ * γ k / 2)⁻¹ = 2 / δ * Real.sqrt (r k / ε) := by
    rw [hγ, Real.sqrt_div' _ (hr k).le, Real.sqrt_div' _ hε.le]
    have h1 : 0 < Real.sqrt (r k) := Real.sqrt_pos.2 (hr k)
    have h2 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    field_simp
  obtain ⟨a1, a2, a3, a4⟩ := ramp_props (dh k) (d k) (by linarith) φ hφ
  obtain ⟨b1, b2, b3, b4⟩ := ramp_props (d (k + 1)) (dh k) (by linarith) φ' hφ'
  rw [e1] at a4; rw [e2] at b4; rw [hL] at a4 b4
  refine ⟨a1, a2, a3, b1, b2, b3, e1, e2, a4, b4, fun n x y => ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hn : (0:ℝ) ≤ 1 / n := by positivity
  have := a4 (x j) (y j)
  have h0 : 0 ≤ |φ (x j) - φ (y j)| := abs_nonneg _
  have hsq : (φ (x j) - φ (y j)) ^ 2 ≤ (2 / δ * Real.sqrt (r k / ε)) ^ 2 * (x j - y j) ^ 2 := by
    rw [← sq_abs, ← sq_abs (x j - y j), ← mul_pow]
    exact pow_le_pow_left₀ h0 this 2
  calc 1 / (n:ℝ) * (φ (x j) - φ (y j)) ^ 2
      ≤ 1 / n * ((2 / δ * Real.sqrt (r k / ε)) ^ 2 * (x j - y j) ^ 2) := by gcongr
    _ = (2 / δ * Real.sqrt (r k / ε)) ^ 2 * (1 / n * (x j - y j) ^ 2) := by ring
