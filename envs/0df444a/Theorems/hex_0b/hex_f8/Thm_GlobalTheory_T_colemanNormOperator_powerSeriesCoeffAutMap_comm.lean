-- Prove2me | Theorems.hex_0b.hex_f8.Thm_GlobalTheory_T_colemanNormOperator_powerSeriesCoeffAutMap_comm
-- name    : GlobalTheory.T.colemanNormOperator_powerSeriesCoeffAutMap_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:20.184032+00:00
-- url     : https://prove2.me/theorems/0bf8c0eb-8f84-4d83-a097-3ff6554cad85
-- title:
--   T: coleman Norm Operator power Series Coeff Aut Map comm
-- statement:
--   The T construction uses the coleman Norm Operator power Series Coeff Aut Map comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement.lean#L6-L7

import Mathlib
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.colemanNormOperator_powerSeriesCoeffAutMap_comm : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R) (h : PowerSeries R), normOp p (smap σ h) = smap σ (normOp p h) := by sorry
