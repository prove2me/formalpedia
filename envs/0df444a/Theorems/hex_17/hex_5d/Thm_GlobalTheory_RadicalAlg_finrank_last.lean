-- Prove2me | Theorems.hex_17.hex_5d.Thm_GlobalTheory_RadicalAlg_finrank_last
-- name    : GlobalTheory.RadicalAlg.finrank_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:28:11.780383+00:00
-- url     : https://prove2.me/theorems/175da103-baf2-56ca-9b12-193f983baf71
-- title:
--   Radical Alg: finrank last
-- statement:
--   The Radical Alg construction uses the finrank last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L306-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L306-L312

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
variable {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
variable {ε W} {j : Fin a → ℕ}

theorem GlobalTheory.RadicalAlg.finrank_last (h : IsIsoFlag ε j W) : Module.finrank ℂ (W (Fin.last a)) = ∑ i, j i := by sorry
