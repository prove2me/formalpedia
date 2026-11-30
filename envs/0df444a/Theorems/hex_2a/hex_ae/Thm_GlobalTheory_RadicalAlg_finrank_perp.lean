-- Prove2me | Theorems.hex_2a.hex_ae.Thm_GlobalTheory_RadicalAlg_finrank_perp
-- name    : GlobalTheory.RadicalAlg.finrank_perp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:16:46.510361+00:00
-- url     : https://prove2.me/theorems/2aaef722-f6df-52c8-bfb2-2adb78d42c8e
-- title:
--   Radical Alg: finrank perp
-- statement:
--   The Radical Alg construction uses the finrank perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L214-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L214-L235

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.RadicalAlg.finrank_perp (U : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ U + Module.finrank ℂ (perp ε U) = n := by sorry
