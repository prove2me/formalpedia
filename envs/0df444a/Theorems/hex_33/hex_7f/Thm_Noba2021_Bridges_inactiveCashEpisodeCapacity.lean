-- Prove2me | Theorems.hex_33.hex_7f.Thm_Noba2021_Bridges_inactiveCashEpisodeCapacity
-- name    : Noba2021.Bridges.inactiveCashEpisodeCapacity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:44:50.869916+00:00
-- url     : https://prove2.me/theorems/337f660b-ebf8-58ae-88ed-1bf2cf96e19b
-- title:
--   Width bound for each half-open active regulator episode
-- statement:
--   The gap stays within the width increment at both left limits. Zero mass of the inactive measure on the episode therefore bounds active cash mass by the width.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.inactiveCashEpisodeCapacity (L R : StieltjesFunction ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hG : ∀ t, L t-R t ∈ Icc 0 ε) (s t : ℝ) (hst : s ≤ t) :
    (R.measure (Ico s t)=0 → L.measure (Ico s t) ≤ ENNReal.ofReal ε) ∧
    (L.measure (Ico s t)=0 → R.measure (Ico s t) ≤ ENNReal.ofReal ε) := by sorry
