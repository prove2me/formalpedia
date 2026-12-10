-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.instTie_of_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:46:32.249952+00:00
-- url     : https://prove2.me/submissions/f70d943b-5659-4882-8c7f-8512647ddfce

import Mathlib
import Definitions.hex_07.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinal
import Definitions.hex_53.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_CovolumeGaugeFrames
import Definitions.hex_e6.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarVolPf
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Theorems.hex_62.hex_4b.Thm_Formalism_L2_SG_ThmSOwn_instTie_of_inst
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.StandardLattice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution {D : D7} {I : AutInst} (h : I = Formalism.L2.SG.InstExistsPf.instOf D) (hV : VolTie D)
    (hI : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolSigIndep D) (hC : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D (VS D).rank) (hcd : cdScaleTie D) :
    InstTie I :=
  instTie_of_inst h (D.sp.Y_sig 0) (D.R.rS + 1)
    (fun τ => by rw [Formalism.L2.SG.InstExistsPf.card_epsV D]; exact D.sp.baseSpace_signature_eq τ) hV hI hC hcd
end Formalism.L2.SG.ThmSOwn
