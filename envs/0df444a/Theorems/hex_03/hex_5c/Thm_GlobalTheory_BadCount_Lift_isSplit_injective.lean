-- Prove2me | Theorems.hex_03.hex_5c.Thm_GlobalTheory_BadCount_Lift_isSplit_injective
-- name    : GlobalTheory.BadCount.Lift.isSplit_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:37.970606+00:00
-- url     : https://prove2.me/theorems/035cac58-7e87-512a-b4df-aac547519484
-- title:
--   Lift: is Split injective
-- statement:
--   The Lift construction uses the is Split injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenInfKerLeOfSemidirectSplit.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenInfKerLeOfSemidirectSplit.lean#L14-L17

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceInfKerLeStatement
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenInfKerLeOfSemidirectSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.Lift
open scoped Classical
variable {G Γ : Type} [Group G] [Group Γ]

theorem GlobalTheory.BadCount.Lift.isSplit_injective {π : Γ →* G} {ι : G →* Γ} (h : IsSplit π ι) : Function.Injective ι := by sorry
