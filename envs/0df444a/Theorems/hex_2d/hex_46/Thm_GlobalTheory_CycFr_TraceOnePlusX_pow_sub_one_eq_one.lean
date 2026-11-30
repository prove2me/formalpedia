-- Prove2me | Theorems.hex_2d.hex_46.Thm_GlobalTheory_CycFr_TraceOnePlusX_pow_sub_one_eq_one
-- name    : GlobalTheory.CycFr.TraceOnePlusX.pow_sub_one_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:14.123288+00:00
-- url     : https://prove2.me/theorems/2d46b43c-333c-4b6f-90e6-ce63cf15ab38
-- title:
--   Trace One Plus X: pow sub one eq one
-- statement:
--   The Trace One Plus X construction uses the pow sub one eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L50-L53

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CycFr.TraceOnePlusX.pow_sub_one_eq_one (hl : l ≠ 2) (u : ℤ_[l]ˣ) (hu : IsOfFinOrder u) : u ^ (l - 1) = 1 := by sorry
