-- Prove2me | solution 1 for KhuranaMittal2026.main_exists
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:24:16.774784+00:00
-- url     : https://prove2.me/submissions/3a5927c1-9b01-4fc5-866f-692f415cf7a4

import Theorems.hex_3c.hex_9d.Thm_KhuranaMittal2026_corollary_2_3
import Theorems.hex_4c.hex_51.Thm_KhuranaMittal2026_example_of_data
import Mathlib

open KhuranaMittal2026

theorem solution : ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧
    ∃ a b : R, a * b ≠ b * a := by
  obtain ⟨A, K, _, _, _, _, _, _, φ, δ₁, δ₂, _, hsr, hu, h₁, h₂, h₃, h₄⟩ := corollary_2_3 ℚ
  exact example_of_data A K δ₁ δ₂ (IsFractionRing.injective A K) hsr hu
    (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) h₁ h₂ h₃ h₄
