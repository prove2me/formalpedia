-- Prove2me | Theorems.hex_0e.hex_bb.Thm_GlobalTheory_FiniteOrders_sphereCard_eq_one
-- name    : GlobalTheory.FiniteOrders.sphereCard_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:51.99811+00:00
-- url     : https://prove2.me/theorems/0ebba3eb-3f55-4fe5-bcc7-14caac324034
-- title:
--   Finite Orders: sphere Card eq one
-- statement:
--   The Finite Orders construction uses the sphere Card eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L183-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L183-L195

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]

theorem GlobalTheory.FiniteOrders.sphereCard_eq_one [Finite K] (hs : ∃ a : K, star a ≠ a) (n : ℕ) {c : K}
    (hc : star c = c) (h0 : c ≠ 0) : sphereCard K n c = sphereCard K n 1 := by sorry
