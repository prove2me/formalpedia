-- Prove2me | Theorems.hex_3c.hex_fa.Thm_GlobalTheory_kummer_aeval_mem_integralClosure
-- name    : GlobalTheory.kummer_aeval_mem_integralClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:12.477893+00:00
-- url     : https://prove2.me/theorems/3cfa54e1-c481-534e-84f2-43e99bc8b11a
-- title:
--   Global Theory: kummer aeval mem integral Closure
-- statement:
--   The Global Theory construction uses the kummer aeval mem integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExtensionPrimeNotMapComapLeSq.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExtensionPrimeNotMapComapLeSq.lean#L7-L17

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_19.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExtensionPrimeNotMapComapLeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.kummer_aeval_mem_integralClosure {A₀ F E : Type} [CommRing A₀] [Field F] [Field E] [Algebra A₀ F]
    [Algebra F E] [Algebra A₀ E] [IsScalarTower A₀ F E] {x : E} (hx : IsIntegral A₀ x)
    (p : (integralClosure A₀ F)[X]) : IsIntegral A₀ (aeval x p) := by sorry
