-- Prove2me | Theorems.hex_2f.hex_45.Thm_GlobalTheory_NilpotentOfTracePowers_trace_mul_aeval
-- name    : GlobalTheory.NilpotentOfTracePowers.trace_mul_aeval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:46.450196+00:00
-- url     : https://prove2.me/theorems/2f453e24-0e05-50c1-a724-0a5a2c18fb63
-- title:
--   Nilpotent Of Trace Powers: trace mul aeval
-- statement:
--   The Nilpotent Of Trace Powers construction uses the trace mul aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNilpotentOfTracePow.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsNilpotentOfTracePow.lean#L7-L12

import Mathlib
import Definitions.hex_f4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNilpotentOfTracePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NilpotentOfTracePowers

theorem GlobalTheory.NilpotentOfTracePowers.trace_mul_aeval {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (h : ∀ k : ℕ, 1 ≤ k → LinearMap.trace K V (f ^ k) = 0) (p : K[X]) :
    LinearMap.trace K V (f * aeval f p) = 0 := by sorry
