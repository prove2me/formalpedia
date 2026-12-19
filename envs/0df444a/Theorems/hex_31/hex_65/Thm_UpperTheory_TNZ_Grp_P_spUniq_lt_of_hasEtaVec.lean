-- Prove2me | Theorems.hex_31.hex_65.Thm_UpperTheory_TNZ_Grp_P_spUniq_lt_of_hasEtaVec
-- name    : UpperTheory.TNZ.Grp.P_spUniq.lt_of_hasEtaVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:48:31.118377+00:00
-- url     : https://prove2.me/theorems/31658bb1-526f-511d-a5a7-8f6abdffbb44
-- title:
--   P sp Uniq: lt of has Eta Vec
-- statement:
--   The P sp Uniq construction uses the lt of has Eta Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L284-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L284-L330

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (I : Representation ℂ (GL (Fin n) k) V)

theorem UpperTheory.TNZ.Grp.P_spUniq.lt_of_hasEtaVec (hI : IsSmooth I) [FiniteDimensional ℂ ↥(G.etaSp (jacU G.e I))]
    {A : Type} [AddCommGroup A] [Module ℂ A] {α : Representation ℂ (GL (Fin n) k) A}
    (S : Subrepresentation I) (f : S.toRepresentation.IntertwiningMap α) (hf : Function.Surjective f)
    (hη : G.HasEtaVec (jacU G.e α)) : dd G I (kerSub I S f) < dd G I S := by sorry
