-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.attempts_fail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:12:06.621106+00:00
-- url     : https://prove2.me/submissions/7a2a6bb4-a4aa-441a-b162-c316f64cfe5e

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ) (F : Fin A → Set Ω) (hmeas : ∀ j, MeasurableSet (F j)) (hind : iIndepSet F μ) (q : ℝ)
    (hF : ∀ j, μ.real (F j) ≤ q) :
    μ.real (⋂ j, F j) ≤ q ^ A := by
  have h := (iIndepSet_iff_meas_biInter hmeas).mp hind Finset.univ
  simp only [Finset.mem_univ, Set.iInter_true] at h
  rw [measureReal_def, h, ENNReal.toReal_prod]
  calc ∏ j, (μ (F j)).toReal = ∏ j, μ.real (F j) := rfl
    _ ≤ ∏ _j : Fin A, q :=
        Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j _ => hF j)
    _ = q ^ A := by simp
