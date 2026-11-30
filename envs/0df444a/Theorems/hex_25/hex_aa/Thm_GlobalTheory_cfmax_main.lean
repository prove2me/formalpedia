-- Prove2me | Theorems.hex_25.hex_aa.Thm_GlobalTheory_cfmax_main
-- name    : GlobalTheory.cfmax_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:19.885258+00:00
-- url     : https://prove2.me/theorems/25aa9fe0-470c-56eb-9227-32e81b2c53bd
-- title:
--   Global Theory: cfmax main
-- statement:
--   The Global Theory construction uses the cfmax main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOne.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalSubfieldMissingElemExpOne.lean#L31-L62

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

theorem GlobalTheory.cfmax_main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (F : Subfield K), (∀ y : K, y ^ p ∈ F) → ∀ f : K, f ∉ F → ∃ L : Subfield K, F ≤ L ∧ f ∉ L ∧ IntermediateField.adjoin L ({f} : Set K) = ⊤ := by sorry
