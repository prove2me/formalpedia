-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSecPf.rpow_le_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:33:17.606884+00:00
-- url     : https://prove2.me/submissions/f426fa44-fed7-4ad5-8259-acba60e62acb

import Mathlib
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
noncomputable section
theorem solution {r τ τ₁ τ₂ : ℝ} (hr : 0 < r) (h₁ : τ₁ ≤ τ) (h₂ : τ ≤ τ₂) : r ^ τ ≤ r ^ τ₁ + r ^ τ₂ := by
  rcases le_total 1 r with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h₂
    have := Real.rpow_nonneg hr.le τ₁
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hr h h₁
    have := Real.rpow_nonneg hr.le τ₂
    linarith
