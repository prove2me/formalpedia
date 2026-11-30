-- Prove2me | solution 1 for Formalism.IncomingBounds.capVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T17:03:42.117606+00:00
-- url     : https://prove2.me/submissions/1d06b599-6ef2-4bdd-af8c-b5c5811ab083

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
import Theorems.hex_11.hex_f3.Thm_Formalism_IncomingBounds_padicValFactorialRatioProd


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
theorem _root_.solution : CapVal := padicValFactorialRatioProd
end Formalism.IncomingBounds
