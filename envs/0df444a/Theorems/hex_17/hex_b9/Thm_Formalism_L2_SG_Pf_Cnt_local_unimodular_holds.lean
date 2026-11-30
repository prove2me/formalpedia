-- Prove2me | Theorems.hex_17.hex_b9.Thm_Formalism_L2_SG_Pf_Cnt_local_unimodular_holds
-- name    : Formalism.L2.SG.Pf.Cnt.local_unimodular_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:43.316183+00:00
-- url     : https://prove2.me/theorems/17b97487-6fbd-50ac-a00f-744f73c68c0a
-- title:
--   Cnt: local unimodular holds
-- statement:
--   The Cnt construction uses the local unimodular holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LocalUnimodularHolds.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/LocalUnimodularHolds.lean#L11-L23

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_98.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsIsomScale
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open NumberField Formalism.HermitianLattices.Ext.L3

theorem Formalism.L2.SG.Pf.Cnt.local_unimodular_holds : Formalism.MainNotions.BridgeRowsGenus.LocUnimod := by sorry
