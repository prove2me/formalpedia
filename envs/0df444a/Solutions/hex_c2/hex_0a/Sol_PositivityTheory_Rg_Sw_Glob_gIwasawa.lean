-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.gIwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:39.853406+00:00
-- url     : https://prove2.me/submissions/24c8785b-3428-4f38-85b4-3c6ba716a458

import Definitions.hex_05.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitSt
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_5f.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GIwasawa
import Theorems.hex_bc.hex_7c.Thm_GlobalTheory_StdUnn_Iwasawa_exists_mul
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : GIwasawa := GlobalTheory.StdUnn.Iwasawa.exists_mul
end PositivityTheory.Rg.Sw.Glob
