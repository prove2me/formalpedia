-- Prove2me | Theorems.hex_43.hex_44.Thm_Formalism_L2_SG_Pf_NcReal_JX_nofib_of
-- name    : Formalism.L2.SG.Pf.NcReal.JX.nofib_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:41:29.474611+00:00
-- url     : https://prove2.me/theorems/43441a65-6e69-57d9-938d-1503724713a3
-- title:
--   JX: nofib of
-- statement:
--   The JX construction uses the nofib of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NofibOf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NofibOf.lean#L15-L18

import Mathlib
import Definitions.hex_e2.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NOinfClosedUnderMulInv
import Definitions.hex_e5.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NofibOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting NumberField

theorem Formalism.L2.SG.Pf.NcReal.JX.nofib_of (hL : NOfibLat) : NOfib := by sorry
