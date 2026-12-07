-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_leaves__f047d97cf823
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:57.726915+00:00
-- url     : https://prove2.me/submissions/c639b1a2-d7fd-4aa8-ba1f-c87470f7dac5

import Mathlib
import Definitions.hex_13.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StarExists2OfGood
import Definitions.hex_a4.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPartPf
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
import Definitions.hex_a2.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermHolds
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_e9.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaRep
import Definitions.hex_2f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaF
import Theorems.hex_ea.hex_fe.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdBeta__of_leaves_1ad131c072ee
import Theorems.hex_82.hex_51.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_uniqC_holds
import Theorems.hex_90.hex_ce.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdN_holds
import Theorems.hex_35.hex_cb.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fStarC_of_route2
import Theorems.hex_5e.hex_88.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_fwdC_of_loc
import Theorems.hex_2f.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_genXi_holds
import Theorems.hex_c4.hex_70.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omega_part_holds
import Theorems.hex_9c.hex_2e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starExists2_holds
import Theorems.hex_ab.hex_41.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdC_of____6354974f591d
import Theorems.hex_f3.hex_74.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf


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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (hC : CtxP u u' F0 what₂) (hLP : LprPart Zd u u' F0 what₂)
    (hRat : BetaRat Zd u u' F0 what₂) (hInt : BetaInt Zd u u' F0 what₂) : FStarC Zd u u' F0 what₂ :=
  fStarC_of_route2 Zd (starExists2_holds Zd u u' F0 what₂ hC)
    (fwdC_of_loc Zd hC.2.1 (omega_part_holds Zd u u' F0 what₂) (genXi_holds Zd) hLP)
    (bwdC_of''' Zd hC (bwdN_holds Zd u u' F0 what₂) (bwdTerm'_holds Zd u u' F0 what₂) (bwdBeta'_of_leaves Zd hRat hInt))
    (Uniq.uniqC_holds Zd u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
