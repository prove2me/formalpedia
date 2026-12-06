-- Prove2me | Theorems.hex_17.hex_55.Thm_PositivityTheory_Rg_BcB_F_Eig_CSD_splitDict
-- name    : PositivityTheory.Rg.BcB.F.Eig.CSD.splitDict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:54:06.207459+00:00
-- url     : https://prove2.me/theorems/1755d160-b63a-5cf3-8462-d1802f4fcee5
-- title:
--   CSD: split Dict
-- statement:
--   The CSD construction uses the split Dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FixedSpaceRankOne/SplitDict.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FixedSpaceRankOne/SplitDict.lean#L8-L8

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_18.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitDictionaryHoldsStatement
import Definitions.hex_02.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FixedSpaceRankOne_SplitDict
import Theorems.hex_16.hex_25.Thm_GlobalTheory_CompanionTheory_SplitPlace_splitDict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.CSD
open PositivityTheory.Rg.BcB.F.Eig

theorem PositivityTheory.Rg.BcB.F.Eig.CSD.splitDict : SplitDict := by sorry
