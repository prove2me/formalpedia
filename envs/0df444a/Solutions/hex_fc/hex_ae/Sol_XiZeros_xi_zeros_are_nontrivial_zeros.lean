-- Prove2me | solution 1 for XiZeros.xi_zeros_are_nontrivial_zeros
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:54:41.106989+00:00
-- url     : https://prove2.me/submissions/fcb43477-d13b-4215-843a-8bf5744871b6

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Theorems.hex_59.hex_19.Thm_XiZeros_xi_eq_half_s_sm1_Lambda
import Theorems.hex_3b.hex_ac.Thm_XiZeros_xi_ne_zero_at_trivial_points
import Theorems.hex_50.hex_a4.Thm_XiZeros_zeta_zero_implies_Lambda_zero
import Theorems.hex_97.hex_8f.Thm_XiZeros_Lambda_zero_implies_zeta_zero
import Theorems.hex_39.hex_0c.Thm_XiZeros_mul_eq_zero_of_ne_zero_left

set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros
namespace XiZeros
theorem _root_.solution :
    ∀ s : ℂ, riemannXi s = 0 ↔ ∃ ρ : NontrivialZero, s = ρ.val := by
  intro s
  constructor
  · -- Forward: ξ(s) = 0 → s is a nontrivial zero
    intro h_xi
    -- First, s must be in the critical strip
    -- If s = 0 or s = 1, then ξ(s) = 1/2 ≠ 0
    have hs0 : s ≠ 0 := by
      intro heq
      rw [heq] at h_xi
      exact xi_ne_zero_at_trivial_points.1 h_xi
    have hs1 : s ≠ 1 := by
      intro heq
      rw [heq] at h_xi
      exact xi_ne_zero_at_trivial_points.2 h_xi
    -- Use ξ(s) = (1/2) s(s-1) Λ(s)
    rw [xi_eq_half_s_sm1_Lambda hs0 hs1] at h_xi
    -- Since s ≠ 0, s ≠ 1, and (1/2) ≠ 0, we have Λ(s) = 0
    have h_Lambda : completedRiemannZeta s = 0 := by
      have h_half : (1 / 2 : ℂ) ≠ 0 := by norm_num
      have h_s : s ≠ 0 := hs0
      have h_sm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h_prod : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero h_half h_s) h_sm1
      exact mul_eq_zero_of_ne_zero_left h_prod h_xi
    -- Prove s is in critical strip using nonvanishing results and functional equation
    have hs_re_lt : s.re < 1 := by
      by_contra h
      push Not at h
      have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re h
      have hG : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one h)
      rw [riemannZeta_def_of_ne_zero hs0, div_ne_zero_iff] at hz
      exact hz.1 h_Lambda
    have hs_re_pos : 0 < s.re := by
      by_contra h
      push Not at h
      have h1ms_re : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
      have h1ms_ne_zero : 1 - s ≠ 0 := by
        intro heq
        exact hs1 (sub_eq_zero.mp heq).symm
      have hz : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1ms_re
      have hL1ms : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub s]
        exact h_Lambda
      have hG : (1 - s).Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < (1 - s).re)
      rw [riemannZeta_def_of_ne_zero h1ms_ne_zero, div_ne_zero_iff] at hz
      exact hz.1 hL1ms
    have hzeta : riemannZeta s = 0 :=
      Lambda_zero_implies_zeta_zero hs_re_pos hs_re_lt hs0 hs1 h_Lambda
    exact ⟨⟨s, hzeta, hs_re_pos, hs_re_lt⟩, rfl⟩
  · -- Backward: s is a nontrivial zero → ξ(s) = 0
    intro ⟨ρ, hρ⟩
    obtain ⟨hρ_zero, hρ_re_pos, hρ_re_lt⟩ := ρ.property
    -- ρ is in critical strip, so ρ ≠ 0 and ρ ≠ 1
    have hs0 : ρ.val ≠ 0 := by
      intro heq
      rw [heq] at hρ_re_pos
      simp at hρ_re_pos
    have hs1 : ρ.val ≠ 1 := by
      intro heq
      rw [heq] at hρ_re_lt
      simp at hρ_re_lt
    rw [hρ]
    -- ξ(ρ) = (1/2) ρ(ρ-1) Λ(ρ)
    rw [xi_eq_half_s_sm1_Lambda hs0 hs1]
    -- Since ζ(ρ) = 0, we have Λ(ρ) = 0 (in the critical strip)
    have h_Lambda : completedRiemannZeta ρ.val = 0 :=
      zeta_zero_implies_Lambda_zero hρ_re_pos hρ_re_lt hρ_zero
    rw [h_Lambda]
    ring
end XiZeros
