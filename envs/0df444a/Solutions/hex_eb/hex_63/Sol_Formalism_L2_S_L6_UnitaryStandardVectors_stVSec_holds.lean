-- Prove2me | solution 1 for Formalism.L2.S.L6.UnitaryStandardVectors.stVSec_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:45:27.658529+00:00
-- url     : https://prove2.me/submissions/b91621e1-6712-4427-a92c-645da48b20cb

import Mathlib
import Definitions.hex_9c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UMatMulInv
import Definitions.hex_21.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OoQuotOfNuQPin
import Theorems.hex_ba.hex_c3.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_coord_eq
import Theorems.hex_11.hex_32.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_continuous_yM
import Theorems.hex_44.hex_03.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u
import Theorems.hex_53.hex_cc.Thm_P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
  (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.S.L6.UnitaryStandardVectors
theorem _root_.solution : StVSec X u u' := by
  intro w hw v
  refine ⟨fun c => yU X u u' w v c hw, ?_, fun c => ⟨inN_u X u u' w v hw c, inN_u' X u u' w v hw c⟩,
    fun c => funext fun p => coord_eq X u u' w v hw c p⟩
  have hY := continuous_yM X u u' w v hw
  unfold yU mkUJ
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨hY, ?_⟩) _
  exact (continuous_const.matrix_mul hY.matrix_conjTranspose).matrix_mul continuous_const
end Formalism.L2.S.L6.UnitaryStandardVectors
