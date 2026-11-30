-- Prove2me | Theorems.hex_15.hex_76.Thm_GlobalTheory_normOp_iterate_congr
-- name    : GlobalTheory.normOp_iterate_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:00.194215+00:00
-- url     : https://prove2.me/theorems/15760f73-1b96-5a66-920f-46f53b612cdd
-- title:
--   Global Theory: norm Op iterate congr
-- statement:
--   The Global Theory construction uses the norm Op iterate congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L21-L34

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongrStatement
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrobStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement
import Definitions.hex_0f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory

theorem GlobalTheory.normOp_iterate_congr : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ →
    ∀ (h : PowerSeries R), IsUnit h → ∀ j : ℕ, ∃ r : PowerSeries R,
      (normOp p)^[j + 1] h = smap σ ((normOp p)^[j] h) + (p : PowerSeries R) ^ (j + 1) * r := by sorry
