-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stVGeo_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:08:21.806476+00:00
-- url     : https://prove2.me/submissions/a24610d1-fbf7-4069-85bb-1836bd0c7f1a

import Mathlib
import Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_5e.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVFix
import Theorems.hex_00.hex_7d.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVFix_holds
import Theorems.hex_3d.hex_dc.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVGeo_of_fix_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (hS : StVSec X u u') :
    StVGeo X u u' := by
  exact stVGeo_of_fix_sec X u u' (stVFix_holds X u u') hS
end Formalism.L2.SG.Pf.Carrier.JointQuot
