-- Prove2me | Theorems.hex_24.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_detGa__b442a8d70744
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_detGa__b442a8d70744
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:07.699486+00:00
-- url     : https://prove2.me/theorems/24c44ba4-9525-5e3d-b6ed-a7605880a0e5
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Uniq det Ga  b442a8d70744: P2 M Formalism L2 SG Pf Frame Global Patching FStar Uniq det Ga  b442a8d70744
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Uniq det Ga  b442a8d70744 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Uniq det Ga  b442a8d70744 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L130-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L130-L156

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_detGa__b442a8d70744 (D : Formalism.BasicNotions.D7) (T T' : D.host.E) (Z : MatZ D) :
    (Ga T T' Z).det = (-1) ^ (D.R.rS + 1) * GZ T T' Z := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«Uniq».«detGa'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_detGa__b442a8d70744
