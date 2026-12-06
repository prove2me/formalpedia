-- Prove2me | Theorems.hex_34.hex_6a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_Xle_tLoc
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.Xle_tLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:32:39.940136+00:00
-- url     : https://prove2.me/theorems/346a848e-2faa-5e10-b783-7e6d1b8376fc
-- title:
--   Iota BP: Xle t Loc
-- statement:
--   The Iota BP construction uses the Xle t Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaB.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaB.lean#L73-L86

import Mathlib
import Definitions.hex_44.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaA
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.Xle_tLoc {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (γ : TermDef.Term D u u' F0 what₂) :
    (locH Zd p).X (tLoc Zd p γ).f' ≤ (locH Zd p).X (locF' Zd p (repF γ)) := by sorry
