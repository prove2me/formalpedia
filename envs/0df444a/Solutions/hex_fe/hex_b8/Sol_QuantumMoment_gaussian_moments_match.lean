-- Prove2me | solution 1 for QuantumMoment.gaussian_moments_match
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:49:47.561492+00:00
-- url     : https://prove2.me/submissions/04be6517-6133-4d7e-a484-84679dbb842a

import Mathlib
import Definitions.hex_ff.hex_90.Def_QuantumMoment_Framework

set_option autoImplicit false
open QuantumMoment MeasureTheory

private noncomputable def model : Framework where
  Wavefunction := Unit
  MixedState := Unit
  wigner := fun _ z => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ =>
    Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => -1) z.2) z.1
  wignerMixed := fun _ _ => -1
  IsGaussian := fun _ => True
  pureToMixed := id
  InConvexHullGaussians := fun _ => True
  hasGaussian := ⟨(), trivial⟩
  hasMixed := ⟨()⟩
  gaussian_in_hull := fun _ _ => trivial

theorem solution : ¬ (∀ (F : Framework) (ψ : F.Wavefunction) (_h : F.IsGaussian ψ),
    ∃ μ : MeasureTheory.Measure (ℝ × ℝ),
      ∀ i j : ℕ, MeasureTheory.Integrable (fun xp : ℝ × ℝ => xp.1 ^ i * xp.2 ^ j) μ ∧
        (∫ x, ∫ p, x ^ i * p ^ j * F.wigner ψ (x, p)) = ∫ xp, xp.1 ^ i * xp.2 ^ j ∂μ) := by
  intro claim
  obtain ⟨μ, hμ⟩ := claim model () trivial
  have h := (hμ 0 0).2
  have bad : (∫ x : ℝ, ∫ p : ℝ, model.wigner () (x, p)) = -1 := by
    have inner (x : ℝ) : (∫ p : ℝ, model.wigner () (x, p)) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (-1 : ℝ)) x := by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [model, hx, integral_indicator measurableSet_Icc]
      · simp [model, hx]
    simp_rw [inner]
    simp [integral_indicator measurableSet_Icc]
  simp only [pow_zero, one_mul] at h
  rw [bad] at h
  have pos : 0 ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ := integral_nonneg fun _ => zero_le_one
  linarith
