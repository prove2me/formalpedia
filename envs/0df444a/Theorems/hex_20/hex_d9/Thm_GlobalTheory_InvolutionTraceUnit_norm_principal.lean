-- Prove2me | Theorems.hex_20.hex_d9.Thm_GlobalTheory_InvolutionTraceUnit_norm_principal
-- name    : GlobalTheory.InvolutionTraceUnit.norm_principal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:38:27.259488+00:00
-- url     : https://prove2.me/theorems/20d9a2af-248c-5b94-9aff-7a53a8dd2c61
-- title:
--   Involution Trace Unit: norm principal
-- statement:
--   The Involution Trace Unit construction uses the norm principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L94-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L94-L132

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

theorem GlobalTheory.InvolutionTraceUnit.norm_principal [IsAdicComplete (maximalIdeal O) O] (s : O →+* O) (hs : ∀ x, s (s x) = x)
    (θ : O) (hθ : θ - s θ ∉ maximalIdeal O) (x : O) (hx : s x = x)
    (hx1 : 1 - x ∈ maximalIdeal O) : ∃ w, w * s w = x := by sorry
