-- Prove2me | Theorems.hex_18.hex_c3.Thm_GlobalTheory_isReduced_of_dualNumber_points_trivial
-- name    : GlobalTheory.isReduced_of_dualNumber_points_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:17.803679+00:00
-- url     : https://prove2.me/theorems/18c3b8d3-d91d-4372-8926-3f8cee5bce60
-- title:
--   Global Theory: is Reduced of dual Number points trivial
-- statement:
--   The Global Theory construction uses the is Reduced of dual Number points trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPointsGenericFinite.lean#L22-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPointsGenericFinite.lean#L22-L94

import Mathlib
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFinite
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

theorem GlobalTheory.isReduced_of_dualNumber_points_trivial : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] (r : R), r ≠ 0 →
    ∀ (C : Type) [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C]
      [Module.Finite (Localization.Away r) C] [Module.Free (Localization.Away r) C],
      (∀ (k : Type) [Field k] [Algebra R k] [Algebra K k] [IsScalarTower R K k] (ψ : C →ₐ[R] DualNumber k),
        ψ = ((TrivSqZeroExt.inlAlgHom R k k).comp (TrivSqZeroExt.fstHom R k k)).comp ψ) → IsReduced C := by sorry
