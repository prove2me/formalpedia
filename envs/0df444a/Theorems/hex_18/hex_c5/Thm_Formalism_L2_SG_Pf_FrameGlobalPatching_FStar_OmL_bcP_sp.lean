-- Prove2me | Theorems.hex_18.hex_c5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_bcP_sp
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmL.bcP_sp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:46.322959+00:00
-- url     : https://prove2.me/theorems/18c50f2b-8ee7-5396-a8ab-2adabc847055
-- title:
--   Om L: bc P sp
-- statement:
--   The Om L construction uses the bc P sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmLocPf.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmLocPf.lean#L125-L137

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_21.hex_5f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
open Formalism.L2.SG.Pf.ScalarFramePf (sF sF' isUnit_sF isUnit_sF')

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmL.bcP_sp (G : Fin (D.R.rS + 1) → (VS D).V) {Ω : (VS D).V}
    (hΩ : Ω ∈ Submodule.span D.host.E (Set.range G)) :
    baseChange₂ D p Ω ∈ Submodule.span (D.s.atP p).Ep (Set.range (gL Zd p G)) := by sorry
