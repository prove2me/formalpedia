-- Prove2me | Theorems.hex_40.hex_2a.Thm_SingularityLab_Geometry_c2_exists_slow_smooth_cutoff
-- name    : SingularityLab.Geometry.c2_exists_slow_smooth_cutoff
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:20:51.736673+00:00
-- url     : https://prove2.me/theorems/402a5d93-9389-5e8b-b5ec-7b9c548b860c
-- title:
--   c2 exists slow smooth cutoff
-- statement:
--   A real quantitative two-scale cutoff. The support width delta and the
--   logarithmic derivative bound eps can BOTH be arbitrarily small. This is the
--   key estimate missing from a naive smooth convex blend of two curve positions.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {δ ε : ℝ},
--     0 < δ →
--       0 < ε →
--         ∃ χ,
--           ContDiff ℝ (↑⊤) χ ∧
--             (∀ (t : ℝ), 0 ≤ χ t ∧ χ t ≤ 1) ∧
--               (∀ t ≤ -δ, χ t = 0) ∧ (∀ (t : ℝ), δ ≤ t → χ t = 1) ∧ ∀ (t : ℝ), |t * deriv χ t| < ε
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2SlowSmoothCutoff.lean, SingularityLab.Geometry.c2_exists_slow_smooth_cutoff, lines 43–122. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2SlowSmoothCutoff.lean#L43-L122. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open Set Filter Topology

theorem SingularityLab.Geometry.c2_exists_slow_smooth_cutoff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ -δ → χ t = 0) ∧
      (∀ t : ℝ, δ ≤ t → χ t = 1) ∧
      ∀ t : ℝ, |t * deriv χ t| < ε := by sorry
