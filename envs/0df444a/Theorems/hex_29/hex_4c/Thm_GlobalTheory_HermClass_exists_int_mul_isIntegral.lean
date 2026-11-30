-- Prove2me | Theorems.hex_29.hex_4c.Thm_GlobalTheory_HermClass_exists_int_mul_isIntegral
-- name    : GlobalTheory.HermClass.exists_int_mul_isIntegral
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:09:43.979078+00:00
-- url     : https://prove2.me/theorems/294c4f54-f845-454d-ab73-800f6f0b4a3c
-- title:
--   Herm Class: exists int mul is Integral
-- statement:
--   The Herm Class construction uses the exists int mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ExistsIntMulIsIntegralOfTrace.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/ExistsIntMulIsIntegralOfTrace.lean#L35-L38

import Mathlib
import Definitions.hex_2b.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsShortOfTraceDet_f72bcdc76e7ca34f
import Definitions.hex_60.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsIntMulIsIntegralOfTrace_d66162b46f1d0309
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HermClass
open Module Submodule NumberField
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HermClass.exists_int_mul_isIntegral {S : Set E} (hS : S.Finite) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ a ∈ S, IsIntegral ℤ ((M : E) * a) := by sorry
