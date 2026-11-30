-- Prove2me | Theorems.hex_42.hex_dd.Thm_GlobalTheory_Ex_AdicNormSum_norm_le_of_mem_span
-- name    : GlobalTheory.Ex.AdicNormSum.norm_le_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:07:06.481451+00:00
-- url     : https://prove2.me/theorems/42dd8308-3e38-5a5e-9437-064eb78bb605
-- title:
--   Adic Norm Sum: norm le of mem span
-- statement:
--   The Adic Norm Sum construction uses the norm le of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasSumOfAdicSumUnitBallExtension.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasSumOfAdicSumUnitBallExtension.lean#L10-L21

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_8f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumOfAdicSumUnitBallExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.AdicNormSum

theorem GlobalTheory.Ex.AdicNormSum.norm_le_of_mem_span {R : Type} [CommRing R] {C : Type} [NormedField C] [IsUltrametricDist C]
    {E : Type} [AddCommGroup E] [Module R E] (φ : R → C) (f : E →+ C)
    (hφ : ∀ (a : R) (y : E), f (a • y) = φ a * f y) (h1 : ∀ a, ‖φ a‖ ≤ 1) (t : Set E) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ y ∈ t, ‖f y‖ ≤ c) : ∀ y ∈ Submodule.span R t, ‖f y‖ ≤ c := by sorry
