-- Prove2me | Theorems.hex_3d.hex_b0.Thm_GlobalTheory_MSpanDecay_Good_mem_Sm
-- name    : GlobalTheory.MSpanDecay.Good.mem_Sm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:58.134057+00:00
-- url     : https://prove2.me/theorems/3db077c2-f445-5c92-856a-9e06456c9eaa
-- title:
--   Good: mem Sm
-- statement:
--   The Good construction uses the mem Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WordAppendSingle.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WordAppendSingle.lean#L51-L51

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.MSpanDecay.Good.mem_Sm {F : GA E a → ℂ} (h : Good F) : F ∈ Sm E a := by sorry
