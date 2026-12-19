-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_weighted_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:10:32.607579+00:00
-- url     : https://prove2.me/submissions/4721951c-e8c6-41a0-ae91-f3e40c40e200

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_20.hex_2f.Thm_CarbonPricingTraffic_lemma_4_1_emission_lipschitz_multi

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    μ * Real.sqrt (∑ ip, (x₂ ip - x₁ ip) ^ 2) ≤
        Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ j, (l₂ j - l₁ j) ^ 2 / w j) ∧
      ∀ j, μ * |Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₁| ≤
        Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) *
          Real.sqrt (∑ j, (l₂ j - l₁ j) ^ 2 / w j) := by
  set Cw := ∑ j, w j * ∑ ip, g0 j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  set S := ∑ j, (l₂ j - l₁ j) ^ 2 / w j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hcs : ∀ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 ≤ S * (∑ k, w k * g0 k ip ^ 2) := by
    intro ip
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => (l₂ k - l₁ k) / Real.sqrt (w k)) (fun k => Real.sqrt (w k) * g0 k ip)
    have e1 : ∀ k, (l₂ k - l₁ k) / Real.sqrt (w k) * (Real.sqrt (w k) * g0 k ip) =
        (l₂ k - l₁ k) * g0 k ip := fun k => by
      have := Real.sqrt_pos.mpr (hw k)
      field_simp
    have e2 : ∀ k, ((l₂ k - l₁ k) / Real.sqrt (w k)) ^ 2 = (l₂ k - l₁ k) ^ 2 / w k :=
      fun k => by rw [div_pow, Real.sq_sqrt (hw k).le]
    have e3 : ∀ k, (Real.sqrt (w k) * g0 k ip) ^ 2 = w k * g0 k ip ^ 2 :=
      fun k => by rw [mul_pow, Real.sq_sqrt (hw k).le]
    simp only [e1, e2, e3] at h
    exact h
  have hsumip : ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 ≤ S * Cw := by
    calc ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2
        ≤ ∑ ip, S * (∑ k, w k * g0 k ip ^ 2) := Finset.sum_le_sum fun ip _ => hcs ip
      _ = S * Cw := by
          rw [← Finset.mul_sum, hCw, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  constructor
  · have hL := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g0 l₁ l₂ x₁ x₂ hx₁ hx₂).2
    have h2 : (μ * Real.sqrt (∑ ip, (x₂ ip - x₁ ip) ^ 2)) ^ 2 ≤ Cw * S := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun ip _ => sq_nonneg _)]
      linarith
    have h3 := (le_abs_self _).trans (Real.abs_le_sqrt h2)
    rwa [Real.sqrt_mul hCw0] at h3
  · intro j
    have hL := lemma_4_1_emission_lipschitz_multi N τ μ hμ hsm g0 l₁ l₂ x₁ x₂ hx₁ hx₂ j
    have hgj : 0 ≤ ∑ ip, g0 j ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
    have h2 : (μ * |Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₁|) ^ 2 ≤
        (∑ ip, g0 j ip ^ 2) * Cw * S := by
      rw [mul_pow, sq_abs]
      calc μ ^ 2 * (Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₁) ^ 2
          ≤ (∑ ip, g0 j ip ^ 2) * ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 := hL
        _ ≤ (∑ ip, g0 j ip ^ 2) * (S * Cw) := mul_le_mul_of_nonneg_left hsumip hgj
        _ = (∑ ip, g0 j ip ^ 2) * Cw * S := by ring
    have h3 := (le_abs_self _).trans (Real.abs_le_sqrt h2)
    rwa [Real.sqrt_mul (mul_nonneg hgj hCw0), Real.sqrt_mul hgj] at h3
