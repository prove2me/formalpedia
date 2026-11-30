-- Prove2me | Theorems.hex_32.hex_ef.Thm_GlobalTheory_InertKummer_valuation_eq_one_of_mem
-- name    : GlobalTheory.InertKummer.valuation_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:10.386773+00:00
-- url     : https://prove2.me/theorems/32ef15c2-01e5-4c7c-a203-0bf4b15f0098
-- title:
--   Inert Kummer: valuation eq one of mem
-- statement:
--   The Inert Kummer construction uses the valuation eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixesAdjoinKummerRootsAndValuesEq.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixesAdjoinKummerRootsAndValuesEq.lean#L8-L12

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_df.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixesAdjoinKummerRootsAndValuesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.InertKummer

theorem GlobalTheory.InertKummer.valuation_eq_one_of_mem {Ω : Type} [Field Ω] (B : ValuationSubring Ω) {x : Ω} (hx : x ∈ B) (hx' : x⁻¹ ∈ B)
    (h0 : x ≠ 0) : B.valuation x = 1 := by sorry
