-- Prove2me | Theorems.hex_1b.hex_69.Thm_GlobalTheory_cfmax_finrank
-- name    : GlobalTheory.cfmax_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:31.711858+00:00
-- url     : https://prove2.me/theorems/1b691f74-9b44-41ae-8c12-53935f6dfa82
-- title:
--   Global Theory: cfmax finrank
-- statement:
--   The Global Theory construction uses the cfmax finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOne.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOne.lean#L8-L29

import Mathlib
import Definitions.hex_ed.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalSubfieldMissingElemExpOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
open Polynomial

theorem GlobalTheory.cfmax_finrank (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (L : Subfield K) (z : K) (hz : z ∉ L) (hzp : z ^ p ∈ L) :
    IsIntegral L z ∧ Module.finrank L (IntermediateField.adjoin L ({z} : Set K)) = p := by sorry
