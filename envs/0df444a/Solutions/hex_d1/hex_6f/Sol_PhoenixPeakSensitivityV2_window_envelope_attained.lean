-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.window_envelope_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:49:00.857063+00:00
-- url     : https://prove2.me/submissions/a4bb72f9-4969-4ecb-8910-454b10752870

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t0 W Δ : Nat) :
    (∃ idxMax : Nat, t0 - Δ ≤ idxMax ∧ idxMax ≤ t0 + Δ ∧
        windowSum p idxMax W = windowMaxOverRadius p t0 W Δ) ∧
    (∃ idxMin : Nat, t0 - Δ ≤ idxMin ∧ idxMin ≤ t0 + Δ ∧
        windowSum p idxMin W = windowMinOverRadius p t0 W Δ) := by
  induction Δ with
  | zero =>
    exact ⟨⟨t0, by omega, by omega, rfl⟩, ⟨t0, by omega, by omega, rfl⟩⟩
  | succ Δ ih =>
    rcases ih with ⟨⟨iMax, h1, h2, hEqMax⟩, ⟨iMin, g1, g2, hEqMin⟩⟩
    constructor
    · simp only [windowMaxOverRadius]
      by_cases c1 : windowMaxOverRadius p t0 W Δ ≥
          max (windowSum p (t0 - (Δ + 1)) W) (windowSum p (t0 + (Δ + 1)) W)
      · refine ⟨iMax, by omega, by omega, ?_⟩; omega
      · by_cases c2 : windowSum p (t0 - (Δ + 1)) W ≥ windowSum p (t0 + (Δ + 1)) W
        · refine ⟨t0 - (Δ + 1), by omega, by omega, ?_⟩; omega
        · refine ⟨t0 + (Δ + 1), by omega, by omega, ?_⟩; omega
    · simp only [windowMinOverRadius]
      by_cases c1 : windowMinOverRadius p t0 W Δ ≤
          min (windowSum p (t0 - (Δ + 1)) W) (windowSum p (t0 + (Δ + 1)) W)
      · refine ⟨iMin, by omega, by omega, ?_⟩; omega
      · by_cases c2 : windowSum p (t0 - (Δ + 1)) W ≤ windowSum p (t0 + (Δ + 1)) W
        · refine ⟨t0 - (Δ + 1), by omega, by omega, ?_⟩; omega
        · refine ⟨t0 + (Δ + 1), by omega, by omega, ?_⟩; omega
