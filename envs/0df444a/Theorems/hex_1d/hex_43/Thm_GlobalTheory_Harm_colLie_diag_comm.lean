-- Prove2me | Theorems.hex_1d.hex_43.Thm_GlobalTheory_Harm_colLie_diag_comm
-- name    : GlobalTheory.Harm.colLie_diag_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:51:37.834053+00:00
-- url     : https://prove2.me/theorems/1d43bf7d-53b5-478b-8465-be78fa0eb633
-- title:
--   Harm: col Lie diag comm
-- statement:
--   The Harm construction uses the col Lie diag comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L176-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L176-L217

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}

theorem GlobalTheory.Harm.colLie_diag_comm [DecidableEq T] [DecidableEq κ] (t t' : T) (i k l : κ) :
    colLie R p q t i i * colLie R p q t' k l - colLie R p q t' k l * colLie R p q t i i =
      (if t = t' then ((if i = k then 1 else 0) - (if i = l then 1 else 0) : R) else 0) •
        colLie R p q t' k l := by sorry
