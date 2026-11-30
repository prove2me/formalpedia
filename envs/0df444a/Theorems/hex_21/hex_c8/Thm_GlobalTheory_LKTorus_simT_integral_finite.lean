-- Prove2me | Theorems.hex_21.hex_c8.Thm_GlobalTheory_LKTorus_simT_integral_finite
-- name    : GlobalTheory.LKTorus.simT_integral_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:05:54.32747+00:00
-- url     : https://prove2.me/theorems/21c84869-2bb0-5632-977f-f5a2c8804f2a
-- title:
--   LKTorus: sim T integral finite
-- statement:
--   The LKTorus construction uses the sim T integral finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatIntOfIsIntegral.lean#L12-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatIntOfIsIntegral.lean#L12-L54

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatIntOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTorus
open GlobalTheory

theorem GlobalTheory.LKTorus.simT_integral_finite (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L)
    (hc : ∀ (τ : L →+* ℂ) (x : L), τ (c x) = (starRingEnd ℂ) (τ x)) :
    {x : Lˣ | x ∈ simT ℚ c ∧ IsIntegral ℤ (x : L) ∧ IsIntegral ℤ ((x⁻¹ : Lˣ) : L)}.Finite := by sorry
