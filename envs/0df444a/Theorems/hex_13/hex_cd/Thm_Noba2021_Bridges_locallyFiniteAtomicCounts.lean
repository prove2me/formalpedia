-- Prove2me | Theorems.hex_13.hex_cd.Thm_Noba2021_Bridges_locallyFiniteAtomicCounts
-- name    : Noba2021.Bridges.locallyFiniteAtomicCounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:32.764915+00:00
-- url     : https://prove2.me/theorems/13cd1d33-0592-5694-bc27-14281de36995
-- title:
--   Finite atomic counts on bounded time strips
-- statement:
--   Every set is null-measurable for a locally finite atomic configuration, and bounded time strips have natural-valued counts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.locallyFiniteAtomicCounts (A : Set (ℝ≥0 × ℝ))
    (hLocal : ∀ t : ℝ≥0, {a∈A | a.1≤t}.Finite) :
    let M := Measure.sum (fun a : A => Measure.dirac a.val)
    (∀ S : Set (ℝ≥0 × ℝ), NullMeasurableSet S M) ∧
    ∀ (t : ℝ≥0) (S : Set (ℝ≥0 × ℝ)), (∀ a∈S, a.1≤t) → ∃ n : ℕ, M S=(n:ℝ≥0∞) := by sorry
