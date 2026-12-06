-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omega_part_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:36:10.79285+00:00
-- url     : https://prove2.me/submissions/c9dc9b8e-41f0-4cf3-83bf-e1ec8caa23b0

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmDetPf
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Definitions.hex_a4.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPartPf
import Theorems.hex_75.hex_00.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_modeMatrixDet_eq_adjointDet
import Theorems.hex_b7.hex_14.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omPart_of
import Theorems.hex_83.hex_d0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omega_local_holds
import Theorems.hex_9b.hex_39.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omega_representative_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : OmPart Zd u u' F0 what₂ :=
  omPart_of Zd (modeMatrixDet_eq_adjointDet Zd u u' F0 what₂) (omega_local_holds Zd u u' F0 what₂) (omega_representative_holds u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
