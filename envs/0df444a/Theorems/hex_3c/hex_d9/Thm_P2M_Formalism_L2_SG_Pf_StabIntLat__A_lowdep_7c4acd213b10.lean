-- Prove2me | Theorems.hex_3c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_StabIntLat__A_lowdep_7c4acd213b10
-- name    : P2M_Formalism_L2_SG_Pf_StabIntLat__A_lowdep_7c4acd213b10
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:02.236421+00:00
-- url     : https://prove2.me/theorems/3cd992c2-adb7-5d37-a5e3-a8041617b156
-- title:
--   P2 M Formalism L2 SG Pf Stab Int Lat  A lowdep 7c4acd213b10: P2 M Formalism L2 SG Pf Stab Int Lat  A lowdep 7c4acd213b10
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Int Lat  A lowdep 7c4acd213b10 construction uses the P2 M Formalism L2 SG Pf Stab Int Lat  A lowdep 7c4acd213b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfLat.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfLat.lean#L69-L82

import Mathlib
import Definitions.hex_b6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TwistC
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))

theorem P2M_Formalism_L2_SG_Pf_StabIntLat__A_lowdep_7c4acd213b10 (q : FreeE w) {y y' : FreeE w → D.host.E} (h : ∀ p, hpr w p < hpr w q → y p = y' p) :
    τA w q y = τA w q y' := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabIntLat».«τA_lowdep» := P2M_Formalism_L2_SG_Pf_StabIntLat__A_lowdep_7c4acd213b10
