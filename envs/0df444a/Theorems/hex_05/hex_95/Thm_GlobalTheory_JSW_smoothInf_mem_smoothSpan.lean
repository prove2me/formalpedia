-- Prove2me | Theorems.hex_05.hex_95.Thm_GlobalTheory_JSW_smoothInf_mem_smoothSpan
-- name    : GlobalTheory.JSW.smoothInf_mem_smoothSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:43.869989+00:00
-- url     : https://prove2.me/theorems/05950afe-2d12-52e9-bdd7-f68628bcc090
-- title:
--   JSW: smooth Inf mem smooth Span
-- statement:
--   The JSW construction uses the smooth Inf mem smooth Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L91-L93

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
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
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep

theorem GlobalTheory.JSW.smoothInf_mem_smoothSpan (π : CuspSub E a) {f : Lie E a → ℂ} (hf : IsTestInf f) {φ : Sm E a} (hφ : φ ∈ π.V) :
    smoothInf f φ.1 ∈ smoothSpan π := by sorry
