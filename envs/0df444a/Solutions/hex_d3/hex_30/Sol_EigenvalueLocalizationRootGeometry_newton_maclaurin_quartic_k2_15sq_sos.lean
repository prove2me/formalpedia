-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.newton_maclaurin_quartic_k2_15sq_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:11:00.40469+00:00
-- url     : https://prove2.me/submissions/4f87096c-0e75-475c-8505-1786da3b3965

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (r₁ r₂ r₃ r₄ : Int) :
    let e₁ := r₁ + r₂ + r₃ + r₄;
    let e₂ := r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄;
    let e₃ := r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄;
    let e₄ := r₁ * r₂ * r₃ * r₄;
    8 * e₂ ^ 2 - 18 * e₁ * e₃
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) ∧
    18 * e₁ * e₃ ≤ 8 * e₂ ^ 2 ∧
    3 * e₃ ^ 2 - 8 * e₂ * e₄
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 ∧
    8 * e₂ * e₄ ≤ 3 * e₃ ^ 2 := by
  intro e₁ e₂ e₃ e₄
  have h1 : 8 * e₂ ^ 2 - 18 * e₁ * e₃
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) := by
    simp only [e₁, e₂, e₃, tripleNewtonSOS]; ring
  have h3 : 3 * e₃ ^ 2 - 8 * e₂ * e₄
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 := by
    simp only [e₁, e₂, e₃, e₄]; ring
  refine ⟨h1, ?_, h3, ?_⟩
  · have : 0 ≤ 8 * e₂ ^ 2 - 18 * e₁ * e₃ := by
      rw [h1]; simp only [tripleNewtonSOS]; positivity
    linarith
  · have : 0 ≤ 3 * e₃ ^ 2 - 8 * e₂ * e₄ := by rw [h3]; positivity
    linarith
