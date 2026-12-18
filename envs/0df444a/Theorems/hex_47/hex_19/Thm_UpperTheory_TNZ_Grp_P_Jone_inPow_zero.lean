-- Prove2me | Theorems.hex_47.hex_19.Thm_UpperTheory_TNZ_Grp_P_Jone_inPow_zero
-- name    : UpperTheory.TNZ.Grp.P_Jone.inPow_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:31:29.254674+00:00
-- url     : https://prove2.me/theorems/47196720-c8a3-57ba-b786-a90b68ef5bab
-- title:
--   P Jone: in Pow zero
-- statement:
--   The P Jone construction uses the in Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJone.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJone.lean#L17-L18

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_f9.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJone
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
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Jone

theorem UpperTheory.TNZ.Grp.P_Jone.inPow_zero (c : ℕ) : InPow c (0 : k) := by sorry
