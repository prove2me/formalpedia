-- Prove2me | Theorems.hex_46.hex_dc.Thm_GlobalTheory_Harm_colWeight_add
-- name    : GlobalTheory.Harm.colWeight_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:51:26.145974+00:00
-- url     : https://prove2.me/theorems/46dcc0a8-d6d4-5a20-85ba-8fa0d639af26
-- title:
--   Harm: col Weight add
-- statement:
--   The Harm construction uses the col Weight add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L137-L139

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

theorem GlobalTheory.Harm.colWeight_add (m m' : Var T p q κ →₀ ℕ) (t : T) (k : κ) :
    colWeight (m + m') t k = colWeight m t k + colWeight m' t k := by sorry
