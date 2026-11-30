-- Prove2me | Theorems.hex_32.hex_20.Thm_GlobalTheory_FiniteOrders_IsOrthonormal_apply_eq_sum
-- name    : GlobalTheory.FiniteOrders.IsOrthonormal.apply_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:33:21.322664+00:00
-- url     : https://prove2.me/theorems/3220fc1c-5e5c-5220-9c20-c62819914dcb
-- title:
--   Is Orthonormal: apply eq sum
-- statement:
--   The Is Orthonormal construction uses the apply eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L275-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L275-L281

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

theorem GlobalTheory.FiniteOrders.IsOrthonormal.apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K V}
    (hb : IsOrthonormal h b) (x y : V) : h x y = ∑ i, b.repr x i * star (b.repr y i) := by sorry
