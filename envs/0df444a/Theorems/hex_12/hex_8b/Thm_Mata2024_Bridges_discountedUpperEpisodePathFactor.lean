-- Prove2me | Theorems.hex_12.hex_8b.Thm_Mata2024_Bridges_discountedUpperEpisodePathFactor
-- name    : Mata2024.Bridges.discountedUpperEpisodePathFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:46:49.977933+00:00
-- url     : https://prove2.me/theorems/128b5ae3-c0c0-5abd-a7af-be26660a7025
-- title:
--   discountedUpperEpisodePathFactor
-- statement:
--   Discounted occupation over one episode is discounted at its start and zero when its start is infinite.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.discountedUpperEpisodePathFactor (α : ℝ) (U D : WithTop ℝ≥0) (f g : ℝ≥0→ℝ) (T : WithTop ℝ≥0)
    (h : ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) →
      D=(s:WithTop ℝ≥0)+T ∧ ∀ u : ℝ≥0,(u:WithTop ℝ≥0)<T → f (s+u)=g u) :
    (∫ t in Ici (0:ℝ),
        if U≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D
        then Real.exp (-α*t)*f t.toNNReal else 0) =
      disc α U * (∫ u in Ici (0:ℝ),
        if (u.toNNReal:WithTop ℝ≥0)<T then Real.exp (-α*u)*g u.toNNReal else 0) := by sorry
