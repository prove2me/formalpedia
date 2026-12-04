-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stVChart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:44:32.832605+00:00
-- url     : https://prove2.me/submissions/c29ef458-b095-4455-89a3-2635e56ee379

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Theorems.hex_b4.hex_fd.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stV_mul
import Theorems.hex_b9.hex_8d.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stV_inv
import Theorems.hex_31.hex_a9.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stCoordV_one
import Theorems.hex_62.hex_2a.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVLaw_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (hK : StVKer X u u')
    (hS : StVSec X u u') : StVChart X u u' := by
  intro w hw v
  obtain ⟨φ, hφ, hφS, hκφ⟩ := hS w hw v
  refine ⟨φ, hφ, hφS, fun y hy => ?_, hκφ⟩
  have law := stVLaw_holds X u u' w hw v
  have hinj : ∀ y ∈ StV X u u' (gamW X u u' w) v, ∀ y' ∈ StV X u u' (gamW X u u' w) v,
      stCoordV X u' w (gamW X u u' w) v y = stCoordV X u' w (gamW X u u' w) v y' → y = y' := by
    intro y hy y' hy' he
    have hi := stV_inv X u u' (gamW X u u' w) v y' hy'
    have h1 := law y'⁻¹ hi y hy
    have h2 := law y'⁻¹ hi y' hy'
    rw [inv_mul_cancel, stCoordV_one, ← he] at h2
    rw [← h2] at h1
    have := hK w hw v (y'⁻¹ * y) (stV_mul X u u' _ v _ _ hi hy) h1
    rw [inv_mul_eq_one] at this
    exact this.symm
  exact hinj _ (hφS _) y hy (hκφ _)
end Formalism.L2.SG.Pf.Carrier.JointQuot
