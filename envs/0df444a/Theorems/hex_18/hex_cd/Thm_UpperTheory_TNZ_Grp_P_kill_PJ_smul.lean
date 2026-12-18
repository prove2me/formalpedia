-- Prove2me | Theorems.hex_18.hex_cd.Thm_UpperTheory_TNZ_Grp_P_kill_PJ_smul
-- name    : UpperTheory.TNZ.Grp.P_kill.PJ_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:11:30.338694+00:00
-- url     : https://prove2.me/theorems/18cd0feb-2b63-5b4a-9b3e-70778aa335d3
-- title:
--   P kill: PJ smul
-- statement:
--   The P kill construction uses the PJ smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PKill.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PKill.lean#L15-L21

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_8f.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PKill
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_kill
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.P_kill.PJ_smul {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (r : ℕ)
    (a : ℂ) (v : V) : G.PJ π r (a • v) = a • G.PJ π r v := by sorry
