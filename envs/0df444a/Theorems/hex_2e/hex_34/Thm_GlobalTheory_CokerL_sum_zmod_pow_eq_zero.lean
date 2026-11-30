-- Prove2me | Theorems.hex_2e.hex_34.Thm_GlobalTheory_CokerL_sum_zmod_pow_eq_zero
-- name    : GlobalTheory.CokerL.sum_zmod_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:51.623547+00:00
-- url     : https://prove2.me/theorems/2e3469c4-bc57-442d-a3fb-0e058396232a
-- title:
--   Coker L: sum zmod pow eq zero
-- statement:
--   The Coker L construction uses the sum zmod pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqId.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqId.lean#L14-L16

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL

theorem GlobalTheory.CokerL.sum_zmod_pow_eq_zero {K : Type} [Field K] (e : ℕ) [NeZero e] {r : K} (hr : r ^ e = 1)
    (h1 : r ≠ 1) : ∑ c : ZMod e, r ^ c.val = 0 := by sorry
