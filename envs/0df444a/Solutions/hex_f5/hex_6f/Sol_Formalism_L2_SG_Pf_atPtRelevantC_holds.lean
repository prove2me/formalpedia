-- Prove2me | solution 1 for Formalism.L2.SG.Pf.atPtRelevantC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:02:02.603578+00:00
-- url     : https://prove2.me/submissions/9c278f9d-2534-4ccd-8fc2-84eeb5681dd3

import Mathlib
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_a4.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_GmapInvOf
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_01.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LiftAtSome
import Theorems.hex_f4.hex_e2.Thm_Formalism_L2_SG_Pf_FinXP_atPtRelevant_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word) :
    AtPtRelevantC X Y u u' := fun t w h =>
  Formalism.L2.SG.Pf.FinXP.atPtRelevant_holds D u u' (X.Fu u) (Y.what₂ u) t w h
end Formalism.L2.SG.Pf
