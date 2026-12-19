-- Prove2me | Theorems.hex_19.hex_44.Thm_UpperTheory_TNZ_Grp_step_Jmul
-- name    : UpperTheory.TNZ.Grp.step_Jmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:31:14.918357+00:00
-- url     : https://prove2.me/theorems/194496d0-77a2-5676-8e58-e871f2f03f25
-- title:
--   Grp: step Jmul
-- statement:
--   The Grp construction uses the step Jmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/P_Jmul.lean#L46-L66

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_da.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_P_Jmul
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

theorem UpperTheory.TNZ.Grp.step_Jmul {n : ℕ} (G : Grp k n) : JacquetMultiplicativeProp G := by sorry
