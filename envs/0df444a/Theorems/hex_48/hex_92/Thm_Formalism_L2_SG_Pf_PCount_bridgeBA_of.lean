-- Prove2me | Theorems.hex_48.hex_92.Thm_Formalism_L2_SG_Pf_PCount_bridgeBA_of
-- name    : Formalism.L2.SG.Pf.PCount.bridgeBA_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:51:23.690479+00:00
-- url     : https://prove2.me/theorems/4892d3de-1424-5e91-b0c0-8c3a95c32dad
-- title:
--   PCount: bridge BA of
-- statement:
--   The PCount construction uses the bridge BA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfIso.lean#L58-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfIso.lean#L58-L79

import Definitions.hex_13.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIntegral
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.MainNotions.S Formalism.L2.SG.Pf.AtPt

theorem Formalism.L2.SG.Pf.PCount.bridgeBA_of (hI : BridgeIso) : BridgeBA := by sorry
