-- Prove2me | Theorems.hex_1e.hex_14.Thm_PositivityTheory_SiegelWeilFormula_Act_ctSplit_of
-- name    : PositivityTheory.SiegelWeilFormula.Act.ctSplit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:07:51.796388+00:00
-- url     : https://prove2.me/theorems/1e146a66-fc1f-53db-b12a-e560268e26d3
-- title:
--   Act: ct Split of
-- statement:
--   The Act construction uses the ct Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/CtSplitOf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/CtSplitOf.lean#L10-L11

import Definitions.hex_15.hex_3f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IndepDom
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Definitions.hex_bd.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PsiTContPer
import Definitions.hex_5a.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SecUnfOfCLaw
import Definitions.hex_91.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act

theorem PositivityTheory.SiegelWeilFormula.Act.ctSplit_of : AuxiliaryPrimeFunction → CoefEx → CTSplit := by sorry
