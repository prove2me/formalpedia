-- Prove2me | Theorems.hex_45.hex_ce.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__last_ed1031c9aad2
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__last_ed1031c9aad2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:54:18.732988+00:00
-- url     : https://prove2.me/theorems/45ce73b0-b139-5f79-a415-b99fdf937b27
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  last ed1031c9aad2: P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  last ed1031c9aad2
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  last ed1031c9aad2 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar loc F  last ed1031c9aad2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemOfBcPMem.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemOfBcPMem.lean#L74-L79

import Mathlib
import Definitions.hex_e7.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdPairOfTermBeta
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
variable {u u' F0 what₂}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__last_ed1031c9aad2 (p : PlF D) {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') :
    locF' Zd p F' (Fin.last D.R.rS) = baseChange₂ D p F'.fl.z := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«locF'_last» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__last_ed1031c9aad2
