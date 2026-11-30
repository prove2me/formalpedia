-- Prove2me | solution 1 for Formalism.IncomingBounds.incomingBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T10:17:17.685117+00:00
-- url     : https://prove2.me/submissions/8cb6ce0c-5e93-4e44-94fd-85b809a6fb1f

import Definitions.hex_60.hex_14.Def_Formalism_IncomingBounds_FlowDegreeBounds_MaxFlowValueAttained
import Definitions.hex_69.hex_48.Def_Formalism_IncomingBounds_FlowDegreeBounds_LemmaF
import Definitions.hex_25.hex_61.Def_Formalism_IncomingBounds_FlowDegreeBounds_LemmaFd
import Definitions.hex_56.hex_b8.Def_Formalism_IncomingBounds_FlowDegreeBounds_BaseTermLeTopTerm
import Definitions.hex_85.hex_8a.Def_Formalism_IncomingBounds_FlowDegreeBounds_PadicValFactorialRatioProd
import Definitions.hex_64.hex_2b.Def_Formalism_IncomingBounds_FlowDegreeBounds_AltChooseSumEqZero
import Definitions.hex_f7.hex_91.Def_Formalism_IncomingBounds_FlowDegreeBounds_IndexLastReductionHolds
import Definitions.hex_19.hex_cc.Def_Formalism_IncomingBounds_FlowDegreeBounds_Cayley
import Definitions.hex_b7.hex_d9.Def_Formalism_IncomingBounds_FlowDegreeBounds_Series
import Definitions.hex_4a.hex_ad.Def_Formalism_IncomingBounds_FlowDegreeBounds_ProdRangeEqFactorialMulProdIco
import Definitions.hex_73.hex_8a.Def_Formalism_IncomingBounds_WeightIdentities
import Theorems.hex_e4.hex_ee.Thm_Formalism_IncomingBounds_incomingBound_of
import Theorems.hex_a8.hex_3a.Thm_Formalism_IncomingBounds_maxFlowValueAttained
import Theorems.hex_61.hex_d2.Thm_Formalism_IncomingBounds_strongDuality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IncomingBounds
namespace Formalism.IncomingBounds
theorem _root_.solution : IncomingBound := incomingBound_of maxFlowValueAttained strongDuality
end Formalism.IncomingBounds
