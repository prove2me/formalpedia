-- Prove2me | Theorems.hex_1b.hex_4f.Thm_GlobalTheory_JSW_SpanModel_mspan_left
-- name    : GlobalTheory.JSW.SpanModel.mspan_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:30.518755+00:00
-- url     : https://prove2.me/theorems/1b4f93c8-e0ec-5e64-88d5-3a5b3f68aefb
-- title:
--   Span Model: mspan left
-- statement:
--   The Span Model construction uses the mspan left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L72-L74

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SpanModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.SpanModel.mspan_left (π : CuspSub E a) {F : GA E a → ℂ} (hF : F ∈ mspan π) (γ : GL (Fin a) E) (g : GA E a) :
    F (ratGL E a γ * g) = F g := by sorry
