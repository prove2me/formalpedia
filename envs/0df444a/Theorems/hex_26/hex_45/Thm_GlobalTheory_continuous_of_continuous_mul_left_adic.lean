-- Prove2me | Theorems.hex_26.hex_45.Thm_GlobalTheory_continuous_of_continuous_mul_left_adic
-- name    : GlobalTheory.continuous_of_continuous_mul_left_adic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:35.929512+00:00
-- url     : https://prove2.me/theorems/2645c8d9-4980-524f-90fa-c2cd0286e604
-- title:
--   Global Theory: continuous of continuous mul left adic
-- statement:
--   The Global Theory construction uses the continuous of continuous mul left adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionFractionField.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDecompositionFractionField.lean#L5-L23

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.continuous_of_continuous_mul_left_adic {O Γ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O]
    (h : IsAdic (IsLocalRing.maximalIdeal O)) [TopologicalSpace Γ] {d : O} (hd : d ≠ 0)
    (f : Γ → O) (hf : Continuous fun g => d * f g) : Continuous f := by sorry
