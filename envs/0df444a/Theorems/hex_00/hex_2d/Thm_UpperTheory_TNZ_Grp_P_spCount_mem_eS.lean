-- Prove2me | Theorems.hex_00.hex_2d.Thm_UpperTheory_TNZ_Grp_P_spCount_mem_eS
-- name    : UpperTheory.TNZ.Grp.P_spCount.mem_eS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:49:10.654181+00:00
-- url     : https://prove2.me/theorems/002d6cb6-6f4c-5377-8646-fd148e88a1ed
-- title:
--   P sp Count: mem e S
-- statement:
--   The P sp Count construction uses the mem e S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L18-L21

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {M W : Type} [Group M] [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spCount.mem_eS {H : Subgroup M} {η : M → ℂ} {ρ : Representation ℂ M W} {w : W} :
    w ∈ eS H η ρ ↔ ∀ m ∈ H, ρ m w = η m • w := by sorry
