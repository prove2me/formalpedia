-- Prove2me | Theorems.hex_33.hex_fd.Thm_UpperTheory_TNZ_Grp_P_spTop_isSmooth_prinSeries
-- name    : UpperTheory.TNZ.Grp.P_spTop.isSmooth_prinSeries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:26:51.424884+00:00
-- url     : https://prove2.me/theorems/33fd04d6-852a-5bde-9d78-2053c3b3290a
-- title:
--   P sp Top: is Smooth prin Series
-- statement:
--   The P sp Top construction uses the is Smooth prin Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L25-L26

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spTop.isSmooth_prinSeries {n : ℕ} (c : Fin n → kˣ →* ℂˣ) : IsSmooth (prinSeries c) := by sorry
