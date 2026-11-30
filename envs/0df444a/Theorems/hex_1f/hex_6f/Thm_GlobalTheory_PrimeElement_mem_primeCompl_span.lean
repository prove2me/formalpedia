-- Prove2me | Theorems.hex_1f.hex_6f.Thm_GlobalTheory_PrimeElement_mem_primeCompl_span
-- name    : GlobalTheory.PrimeElement.mem_primeCompl_span
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:42:38.784029+00:00
-- url     : https://prove2.me/theorems/1f6f4192-09e2-4255-a8d9-3066fbfad65e
-- title:
--   Prime Element: mem prime Compl span
-- statement:
--   The Prime Element construction uses the mem prime Compl span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L12-L14

import Mathlib
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitAlgebraMapEqOfValuationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrimeElement
variable {R : Type*} [CommRing R] {π : R}

theorem GlobalTheory.PrimeElement.mem_primeCompl_span [(Ideal.span {π}).IsPrime] {b : R} :
    b ∈ (Ideal.span {π}).primeCompl ↔ ¬ π ∣ b := by sorry
