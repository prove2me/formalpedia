-- Prove2me | solution 1 for HKOT23.FiniteSampler.haar_average_equal_representation_images
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:11.864848+00:00
-- url     : https://prove2.me/submissions/365a8f33-96a2-407f-9eff-65aa3e1ea308

import Mathlib

set_option autoImplicit false
set_option linter.all false

open MeasureTheory

theorem solution {G H R : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [Group H] [MeasurableSpace H] [MeasurableMul H]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
    (A : G →* R) (B : H →* R) (hA : Integrable A μ) (hB : Integrable B ν)
    (hAB : Set.range A = Set.range B) :
    (∫ g, A g ∂μ) = ∫ h, B h ∂ν := by
  let a := ∫ g, A g ∂μ
  let b := ∫ h, B h ∂ν
  have actR (g : G) : a*A g = a := by
    rw [← integral_mul_const_of_integrable hA]
    simp_rw [← map_mul]
    exact integral_mul_right_eq_self (μ:=μ) A g
  have actL (h : H) : B h*b = b := by
    rw [← integral_const_mul_of_integrable hB]
    simp_rw [← map_mul]
    exact integral_mul_left_eq_self (μ:=ν) B h
  have hleft (h : H) : a*B h = a := by
    obtain ⟨g,hg⟩ : B h ∈ Set.range A := hAB.symm ▸ Set.mem_range_self h
    simpa [hg] using actR g
  have hright (g : G) : A g*b = b := by
    obtain ⟨h,hh⟩ : A g ∈ Set.range B := hAB ▸ Set.mem_range_self g
    simpa [hh] using actL h
  have H₁ : a*b = a := by
    rw [← integral_const_mul_of_integrable hB]
    simp_rw [hleft]
    simp
  have H₂ : a*b = b := by
    rw [← integral_mul_const_of_integrable hA]
    simp_rw [hright]
    simp
  exact H₁.symm.trans H₂
