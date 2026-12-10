-- Prove2me | Theorems.hex_3f.hex_bf.Thm_Mata2024_Bridges_translatedSegmentContact
-- name    : Mata2024.Bridges.translatedSegmentContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:43.524161+00:00
-- url     : https://prove2.me/theorems/3fbf13d4-1bfc-56b5-a852-8f50e2dbf734
-- title:
--   Local boundary contact implies global segment contact
-- statement:
--   A translated half-open interval restriction preserves the boundary contact after changing segment coordinates.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Mata2024.Bridges.translatedSegmentContact (A : Measure ℝ) (τ σ : ℝ) (K J : Set ℝ)
    (hK : MeasurableSet K) (hJ : A Jᶜ = 0) (hn : A (Iio 0) = 0)
    (hContact : ∀ s ∈ Ico 0 (σ-τ), s ∈ J → τ+s ∈ K) :
    ((A.restrict (Iio (σ-τ))).map (fun s => τ+s)) Kᶜ = 0 := by sorry
