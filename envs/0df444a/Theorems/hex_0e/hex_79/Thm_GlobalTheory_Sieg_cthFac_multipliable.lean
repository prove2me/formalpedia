-- Prove2me | Theorems.hex_0e.hex_79.Thm_GlobalTheory_Sieg_cthFac_multipliable
-- name    : GlobalTheory.Sieg.cthFac_multipliable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:40:44.276261+00:00
-- url     : https://prove2.me/theorems/0e79b2bc-1530-47b8-98ee-e507af2650cb
-- title:
--   Sieg: cth Fac multipliable
-- statement:
--   The Sieg construction uses the cth Fac multipliable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CthFacMultipliable.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CthFacMultipliable.lean#L17-L38

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CthFacMultipliable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold

theorem GlobalTheory.Sieg.cthFac_multipliable : ∀ (c : ℕ) (q t : ℂ), ‖q‖ < 1 → t ≠ 0 →
    Multipliable (fun m : ℕ => _root_.GlobalTheory.Sieg.cthFac c q t (m + 1)) := by sorry
