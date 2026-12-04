-- Prove2me | Theorems.hex_09.hex_48.Thm_GlobalTheory_InvolutionTraceUnit_exists_trace_unit
-- name    : GlobalTheory.InvolutionTraceUnit.exists_trace_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:38:19.050402+00:00
-- url     : https://prove2.me/theorems/0948ccf4-ee63-578e-8398-c98f93e9ce52
-- title:
--   Involution Trace Unit: exists trace unit
-- statement:
--   The Involution Trace Unit construction uses the exists trace unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L79-L92

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]

theorem GlobalTheory.InvolutionTraceUnit.exists_trace_unit (s : O →+* O) (hs : ∀ x, s (s x) = x) (θ : O)
    (hθ : θ - s θ ∉ maximalIdeal O) : ∃ t : O, IsUnit (t + s t) ∧ IsUnit (t * s t) := by sorry
