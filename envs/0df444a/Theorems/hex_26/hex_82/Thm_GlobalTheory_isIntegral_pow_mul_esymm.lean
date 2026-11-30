-- Prove2me | Theorems.hex_26.hex_82.Thm_GlobalTheory_isIntegral_pow_mul_esymm
-- name    : GlobalTheory.isIntegral_pow_mul_esymm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:01.747143+00:00
-- url     : https://prove2.me/theorems/26828c11-33e8-5ea3-99fd-e389407bab9c
-- title:
--   Global Theory: is Integral pow mul esymm
-- statement:
--   The Global Theory construction uses the is Integral pow mul esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegral.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegral.lean#L6-L20

import Mathlib
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory

theorem GlobalTheory.isIntegral_pow_mul_esymm (s : Multiset ℂ) (c : ℂ) (m : ℕ)
    (h : ∀ w ∈ s, IsIntegral ℤ (c * w)) : IsIntegral ℤ (c ^ m * s.esymm m) := by sorry
