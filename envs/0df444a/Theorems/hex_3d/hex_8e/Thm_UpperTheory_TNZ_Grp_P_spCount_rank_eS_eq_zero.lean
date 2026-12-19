-- Prove2me | Theorems.hex_3d.hex_8e.Thm_UpperTheory_TNZ_Grp_P_spCount_rank_eS_eq_zero
-- name    : UpperTheory.TNZ.Grp.P_spCount.rank_eS_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:39:00.993463+00:00
-- url     : https://prove2.me/theorems/3d8e9cd9-bb1d-5f04-bc41-588f4170b9c0
-- title:
--   P sp Count: rank e S eq zero
-- statement:
--   The P sp Count construction uses the rank e S eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L41-L44

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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

theorem UpperTheory.TNZ.Grp.P_spCount.rank_eS_eq_zero (H : Subgroup M) (η : M → ℂ) (ρ : Representation ℂ M W)
    (hz : ∀ w ∈ eS H η ρ, w = 0) : Module.rank ℂ ↥(eS H η ρ) = 0 := by sorry
