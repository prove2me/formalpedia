-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.comatrix_word_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:34.311752+00:00
-- url     : https://prove2.me/submissions/2d5b6d6a-7be9-4e5c-a1bc-1b2fcb58eabc

import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Definitions.hex_08.hex_38.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ComatrixWordBound
import Theorems.hex_10.hex_f6.Thm_CompanionTheory_Lime_T3_kFiniteWordBound_indefUnitary
import Theorems.hex_b4.hex_f2.Thm_PositivityTheory_UnitaryDecomposition_Com_comat_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution : Comat := comat_of CompanionTheory.Lime.T3.kFiniteWordBound_indefUnitary
end PositivityTheory.UnitaryDecomposition.Com
