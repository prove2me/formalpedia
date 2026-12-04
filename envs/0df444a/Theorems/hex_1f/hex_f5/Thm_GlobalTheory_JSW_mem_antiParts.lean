-- Prove2me | Theorems.hex_1f.hex_f5.Thm_GlobalTheory_JSW_mem_antiParts
-- name    : GlobalTheory.JSW.mem_antiParts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:39.928973+00:00
-- url     : https://prove2.me/theorems/1ff52e62-9aa3-5d21-99fb-93c65468a004
-- title:
--   JSW: mem anti Parts
-- statement:
--   The JSW construction uses the mem anti Parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurEqJtDet.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurEqJtDet.lean#L28-L30

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.mem_antiParts {m d : ℕ} {l : Fin m → ℕ} : l ∈ antiParts m d ↔ ∑ i, l i = d ∧ Antitone l := by sorry
