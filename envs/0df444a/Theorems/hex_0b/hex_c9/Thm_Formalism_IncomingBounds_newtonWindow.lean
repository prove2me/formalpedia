-- Prove2me | Theorems.hex_0b.hex_c9.Thm_Formalism_IncomingBounds_newtonWindow
-- name    : Formalism.IncomingBounds.newtonWindow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:41:34.25631+00:00
-- url     : https://prove2.me/theorems/0bc9e1db-7927-538e-bb56-518a9d16621b
-- title:
--   Incoming Bounds: newton Window
-- statement:
--   The Incoming Bounds construction uses the newton Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/IncomingBounds/WeightIdentities.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/IncomingBounds/WeightIdentities.lean#L28-L28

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IncomingBounds

theorem Formalism.IncomingBounds.newtonWindow : NewtonWindow := by sorry
