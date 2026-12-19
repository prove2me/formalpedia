-- Prove2me | Theorems.hex_21.hex_63.Thm_UpperTheory_TNZ_Grp_P_spUniq_dd_modular
-- name    : UpperTheory.TNZ.Grp.P_spUniq.dd_modular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:26:47.379174+00:00
-- url     : https://prove2.me/theorems/216304ef-9fec-5522-9855-2456d1d1935d
-- title:
--   P sp Uniq: dd modular
-- statement:
--   The P sp Uniq construction uses the dd modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L248-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L248-L256

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem UpperTheory.TNZ.Grp.P_spUniq.dd_modular (hI : IsSmooth I) [FiniteDimensional ℂ ↥(G.etaSp (jacU G.e I))] (X Y : Subrepresentation I) :
    dd G I (X ⊔ Y) + dd G I (X ⊓ Y) = dd G I X + dd G I Y := by sorry
