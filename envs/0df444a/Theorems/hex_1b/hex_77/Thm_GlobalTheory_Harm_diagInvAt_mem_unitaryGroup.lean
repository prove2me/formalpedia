-- Prove2me | Theorems.hex_1b.hex_77.Thm_GlobalTheory_Harm_diagInvAt_mem_unitaryGroup
-- name    : GlobalTheory.Harm.diagInvAt_mem_unitaryGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:31.288776+00:00
-- url     : https://prove2.me/theorems/1b7709a0-f6c7-5d07-9a19-891ccea8bd19
-- title:
--   Harm: diag Inv At mem unitary Group
-- statement:
--   The Harm construction uses the diag Inv At mem unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L334-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L334-L344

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

theorem GlobalTheory.Harm.diagInvAt_mem_unitaryGroup (k : κ) (u : ℂˣ) (hu : (u : ℂ) * star (u : ℂ) = 1) :
    ((diagInvAt k u : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by sorry
