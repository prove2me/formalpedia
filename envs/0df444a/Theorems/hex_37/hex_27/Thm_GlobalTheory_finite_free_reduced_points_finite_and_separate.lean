-- Prove2me | Theorems.hex_37.hex_27.Thm_GlobalTheory_finite_free_reduced_points_finite_and_separate
-- name    : GlobalTheory.finite_free_reduced_points_finite_and_separate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:29.521662+00:00
-- url     : https://prove2.me/theorems/37271b6c-4067-519c-adf9-25462d82e48c
-- title:
--   Global Theory: finite free reduced points finite and separate
-- statement:
--   The Global Theory construction uses the finite free reduced points finite and separate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteFreePointsSeparate.lean#L7-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteFreePointsSeparate.lean#L7-L65

import Mathlib
import Definitions.hex_2b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.finite_free_reduced_points_finite_and_separate
    (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K]
    (r : R) (hr : r ≠ 0)
    (C : Type) [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C]
    [IsScalarTower R (Localization.Away r) C]
    [Module.Finite (Localization.Away r) C] [Module.Free (Localization.Away r) C] (hC : IsReduced C) :
    Finite (C →ₐ[R] K) ∧ ∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0 := by sorry
