-- Prove2me | Theorems.hex_15.hex_06.Thm_GlobalTheory_Harm_mulSingle_mem_unitaryGroup
-- name    : GlobalTheory.Harm.mulSingle_mem_unitaryGroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:04:47.106575+00:00
-- url     : https://prove2.me/theorems/15068963-2f4c-461c-b358-a3465e5524e5
-- title:
--   Harm: mul Single mem unitary Group
-- statement:
--   The Harm construction uses the mul Single mem unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L328-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L328-L332

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.mulSingle_mem_unitaryGroup (t : T) (g : GL κ ℂ) (hg : (g : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ)
    (t' : T) : (((Pi.mulSingle t g : T → GL κ ℂ) t' : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by sorry
