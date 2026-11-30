-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.satake_parameters_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:12:31.694414+00:00
-- url     : https://prove2.me/submissions/1a50af7f-5476-47c6-b37d-3e8cce7a3b89

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RamanujanLiftTower136.Tower.ST136

theorem normSq_eq (p l : ℝ) (β γ : ℂ) (hp : 0 < p) (hs : β + γ = (l : ℂ)) (hm : β * γ = (p : ℂ))
    (hl : |l| ≤ 2 * Real.sqrt p) : Complex.normSq β = p ∧ Complex.normSq γ = p := by
  have hre : β.re + γ.re = l := by simpa using congrArg Complex.re hs
  have him : β.im + γ.im = 0 := by simpa using congrArg Complex.im hs
  have hmr : β.re * γ.re - β.im * γ.im = p := by simpa using congrArg Complex.re hm
  have hmi : β.re * γ.im + β.im * γ.re = 0 := by simpa using congrArg Complex.im hm
  have hgi : γ.im = -β.im := by linarith
  have hl2 : l ^ 2 ≤ 4 * p := by
    have h0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
    have : l ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
    nlinarith
  rw [hgi] at hmr hmi
  have key : β.im * (γ.re - β.re) = 0 := by linarith
  rcases mul_eq_zero.mp key with h | h
  · rw [h] at hmr
    simp only [mul_zero, neg_zero, sub_zero] at hmr
    have hd : (β.re - γ.re) ^ 2 = l ^ 2 - 4 * p := by
      have e : (β.re - γ.re) ^ 2 = (β.re + γ.re) ^ 2 - 4 * (β.re * γ.re) := by ring
      rw [e, hre, hmr]
    have he : β.re = γ.re := by nlinarith [sq_nonneg (β.re - γ.re)]
    constructor
    · rw [Complex.normSq_apply, h]; nlinarith
    · rw [Complex.normSq_apply, hgi, h]; nlinarith
  · have he : γ.re = β.re := by linarith
    constructor
    · rw [Complex.normSq_apply]; rw [he] at hmr; nlinarith
    · rw [Complex.normSq_apply, hgi, he]; rw [he] at hmr; nlinarith

theorem norm_of_normSq (z : ℂ) (p : ℝ) (h : Complex.normSq z = p) : ‖z‖ = Real.sqrt p := by
  rw [← h, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem satake (p l : ℝ) (β γ : ℂ) (hp : 0 < p) (hs : β + γ = (l : ℂ)) (hm : β * γ = (p : ℂ)) :
    ((‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p) → |l| ≤ 2 * Real.sqrt p) ∧
    (|l| ≤ 2 * Real.sqrt p → ‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p) := by
  constructor
  · rintro ⟨h1, h2⟩
    have : ‖(l : ℂ)‖ ≤ ‖β‖ + ‖γ‖ := by rw [← hs]; exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · intro hl
    obtain ⟨h1, h2⟩ := normSq_eq p l β γ hp hs hm hl
    exact ⟨norm_of_normSq β p h1, norm_of_normSq γ p h2⟩

end RamanujanLiftTower136.Tower.ST136

theorem solution :
    ∀ (p l : ℝ) (β γ : ℂ), 0 < p → β + γ = (l : ℂ) → β * γ = (p : ℂ) →
      (((‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p) → |l| ≤ 2 * Real.sqrt p) ∧
       (|l| ≤ 2 * Real.sqrt p → ‖β‖ = Real.sqrt p ∧ ‖γ‖ = Real.sqrt p)) :=
  fun p l β γ hp hs hm => RamanujanLiftTower136.Tower.ST136.satake p l β γ hp hs hm
