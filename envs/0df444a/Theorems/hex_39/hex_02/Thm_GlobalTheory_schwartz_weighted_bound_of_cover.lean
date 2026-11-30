-- Prove2me | Theorems.hex_39.hex_02.Thm_GlobalTheory_schwartz_weighted_bound_of_cover
-- name    : GlobalTheory.schwartz_weighted_bound_of_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:57.504985+00:00
-- url     : https://prove2.me/theorems/3902ec84-09e2-522f-81b5-6bb7fea3ad4d
-- title:
--   Global Theory: schwartz weighted bound of cover
-- statement:
--   The Global Theory construction uses the schwartz weighted bound of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBounds.lean#L6-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBounds.lean#L6-L44

import Mathlib
import Definitions.hex_6e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology
open GlobalTheory

theorem GlobalTheory.schwartz_weighted_bound_of_cover {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : SchwartzMap D ℂ) (m n : ℕ) {K R δ η : ℝ} (hR : 0 < R) (t : Set D)
    (hcov : closedBall (0 : D) R ⊆ ⋃ y ∈ t, ball y δ)
    (hη : ∀ y ∈ t, ‖iteratedFDeriv ℝ n g y‖ ≤ η)
    (h1 : SchwartzMap.seminorm ℂ (m + 1) n g ≤ K) (h2 : SchwartzMap.seminorm ℂ 0 (n + 1) g ≤ K) :
    ∀ x : D, ‖x‖ ^ m * ‖iteratedFDeriv ℝ n g x‖ ≤ max (K / R) (R ^ m * (η + K * δ)) := by sorry
