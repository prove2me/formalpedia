-- Prove2me | Theorems.hex_1d.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_whitGenEqOf
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.whitGenEqOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:35:19.599605+00:00
-- url     : https://prove2.me/theorems/1dba357f-efb0-5496-9af0-653e3bd9933f
-- title:
--   WQ: whit Gen Eq Of
-- statement:
--   The WQ construction uses the whit Gen Eq Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/WqMain.lean#L10-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/WqMain.lean#L10-L127

import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq
import Definitions.hex_99.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_WqMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.whitGenEqOf : WhitGenEqOf := by sorry
