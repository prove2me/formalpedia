-- Prove2me | Theorems.hex_1f.hex_ad.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starCoh_of_P__ce2eed42b8a4
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starCoh_of_P__ce2eed42b8a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:16:48.525331+00:00
-- url     : https://prove2.me/theorems/1fad8270-e130-5674-a640-2ada67201e0e
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar star Coh of P  ce2eed42b8a4: P2 M Formalism L2 SG Pf Frame Global Patching FStar star Coh of P  ce2eed42b8a4
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar star Coh of P  ce2eed42b8a4 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar star Coh of P  ce2eed42b8a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfB.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfB.lean#L56-L58

import Mathlib
import Definitions.hex_6e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPf
import Definitions.hex_07.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfB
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CohCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
variable {u u' F0 what₂}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starCoh_of_P__ce2eed42b8a4 (hGen : CohGen Zd u u' F0 what₂) (hLp : CohLp Zd u u' F0 what₂) (hIo : CohIota Zd u u' F0 what₂)
    (hGood : CohGood Zd u u' F0 what₂) : CtxP u u' F0 what₂ → StarCoh Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«starCoh_of_P'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starCoh_of_P__ce2eed42b8a4
