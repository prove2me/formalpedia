-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.chainEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:16.979629+00:00
-- url     : https://prove2.me/submissions/127ccb76-0515-4636-a90b-691a4962d033

import Definitions.hex_3a.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ChainPlug
import Definitions.hex_57.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterHolds
import Definitions.hex_a5.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ChainFinal
import Theorems.hex_e7.hex_49.Thm_PositivityTheory_Rg_BcB_F_F0_chain_existence_of_global_character
import Theorems.hex_b1.hex_4a.Thm_PositivityTheory_Rg_BcB_G8_global_character_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
namespace PositivityTheory.Rg.BcB.F.F0
theorem _root_.solution : PositivityTheory.Rg.BcB.F.ChainEx := chain_existence_of_global_character PositivityTheory.Rg.BcB.G8.global_character_holds
end PositivityTheory.Rg.BcB.F.F0
