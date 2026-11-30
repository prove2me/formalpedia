-- Prove2me | Theorems.hex_1d.hex_62.Thm_GlobalTheory_Kg_codOp_eq
-- name    : GlobalTheory.Kg.codOp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:03:29.235012+00:00
-- url     : https://prove2.me/theorems/1d62135b-de5c-5b5f-b25b-f0a683314b98
-- title:
--   Kg: cod Op eq
-- statement:
--   The Kg construction uses the cod Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L147-L149

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ}

theorem GlobalTheory.Kg.codOp_eq {ε : T → Fin n → Bool} (E : T → Fin n → Fin n → Module.End ℂ M)
    (ξ : T → Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    codOp (ε := ε) E ξ = fun x => trOp (famB M ξ) x - trOp (famA d E) x := by sorry
