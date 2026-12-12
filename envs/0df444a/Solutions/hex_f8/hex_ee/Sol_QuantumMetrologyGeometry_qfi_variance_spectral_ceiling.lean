-- Prove2me | solution 1 for QuantumMetrologyGeometry.qfi_variance_spectral_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:32:22.637364+00:00
-- url     : https://prove2.me/submissions/0513e3ca-4c5a-404a-b22c-3e2f68c77899

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      sumWeightedSqDiff l * ((pmax + pmin) * (pmax + pmin)) ≤
      (pmax - pmin) * (pmax - pmin) * sumWeightedSqSum l := by
  intro l
  induction l with
  | nil => intro _; simp [sumWeightedSqDiff, sumWeightedSqSum]
  | cons x rest ih =>
    obtain ⟨w, pj, pk⟩ := x
    intro h
    obtain ⟨hw, h1, h2, h3, h4, hr⟩ := h
    have ih' := ih hr
    simp only [sumWeightedSqDiff, sumWeightedSqSum]
    have key : ((pj - pk) * (pj - pk)) * ((pmax + pmin) * (pmax + pmin)) ≤
        (pmax - pmin) * (pmax - pmin) * ((pj + pk) * (pj + pk)) := by
      have hM : 0 ≤ pmax := by linarith
      have hA : 0 ≤ (pmax - pmin) * (pj + pk) - (pmax + pmin) * (pj - pk) := by
        nlinarith [mul_nonneg hM (sub_nonneg.2 h3), mul_nonneg hp0 (sub_nonneg.2 h2)]
      have hB : 0 ≤ (pmax - pmin) * (pj + pk) + (pmax + pmin) * (pj - pk) := by
        nlinarith [mul_nonneg hM (sub_nonneg.2 h1), mul_nonneg hp0 (sub_nonneg.2 h4)]
      nlinarith [mul_nonneg hA hB]
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith
