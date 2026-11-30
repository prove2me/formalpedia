-- Prove2me | Theorems.hex_0b.hex_c9.Thm_GlobalTheory_ringHom_pow_eq_one_of_finite_range
-- name    : GlobalTheory.ringHom_pow_eq_one_of_finite_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:05.342808+00:00
-- url     : https://prove2.me/theorems/0bc99a8e-1a60-48b9-9d52-95159c548741
-- title:
--   Global Theory: ring Hom pow eq one of finite range
-- statement:
--   The Global Theory construction uses the ring Hom pow eq one of finite range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L40-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L40-L64

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.ringHom_pow_eq_one_of_finite_range {k : Type} [Field k] {C : Type} [CommRing C]
    (ψ : C →+* k) [Finite ψ.range] (a : C) (ha : ψ a ≠ 0) (m : ℕ)
    (hm : (Nat.card ψ.range).factorial ∣ m) : ψ a ^ m = 1 := by sorry
