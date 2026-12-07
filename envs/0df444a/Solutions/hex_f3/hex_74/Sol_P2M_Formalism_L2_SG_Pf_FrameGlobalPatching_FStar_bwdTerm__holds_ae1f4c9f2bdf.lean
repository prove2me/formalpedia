-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:19.112196+00:00
-- url     : https://prove2.me/submissions/9ccf2ed1-48b8-42bc-b1d5-9f483541eca7

import Mathlib
import Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermOfGx
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Definitions.hex_a2.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermHolds
import Theorems.hex_fe.hex_f5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_genXiRev_holds
import Theorems.hex_e8.hex_03.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of_gx_98ddefc3de45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u))
  (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : BwdTerm' Zd u u' F0 what₂ := bwdTerm'_of_gx (genXiRev_holds Zd)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
