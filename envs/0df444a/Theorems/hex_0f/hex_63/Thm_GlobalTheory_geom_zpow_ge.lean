-- Prove2me | Theorems.hex_0f.hex_63.Thm_GlobalTheory_geom_zpow_ge
-- name    : GlobalTheory.geom_zpow_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:46.805419+00:00
-- url     : https://prove2.me/theorems/0f633d69-74e1-4625-86ae-71e8acb97200
-- title:
--   Global Theory: geom zpow ge
-- statement:
--   The Global Theory construction uses the geom zpow ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L40-L60

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section

theorem GlobalTheory.geom_zpow_ge (a : ℤ) (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    Summable (fun k : ℤ => ‖if a ≤ k then r ^ k else 0‖) ∧
      HasSum (fun k : ℤ => if a ≤ k then r ^ k else 0) (r ^ a * (1 - r)⁻¹) := by sorry
