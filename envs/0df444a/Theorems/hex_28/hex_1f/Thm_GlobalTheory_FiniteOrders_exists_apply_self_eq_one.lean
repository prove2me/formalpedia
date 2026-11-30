-- Prove2me | Theorems.hex_28.hex_1f.Thm_GlobalTheory_FiniteOrders_exists_apply_self_eq_one
-- name    : GlobalTheory.FiniteOrders.exists_apply_self_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:34:42.100445+00:00
-- url     : https://prove2.me/theorems/281f477c-4150-46d7-b7be-142a6c3c70ce
-- title:
--   Finite Orders: exists apply self eq one
-- statement:
--   The Finite Orders construction uses the exists apply self eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L283-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L283-L304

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
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}

theorem GlobalTheory.FiniteOrders.exists_apply_self_eq_one [Finite K] (hs : ∃ a : K, star a ≠ a)
    (hh : ∀ x y, h y x = star (h x y)) {x y : V} (hxy : h x y ≠ 0) : ∃ v, h v v = 1 := by sorry
