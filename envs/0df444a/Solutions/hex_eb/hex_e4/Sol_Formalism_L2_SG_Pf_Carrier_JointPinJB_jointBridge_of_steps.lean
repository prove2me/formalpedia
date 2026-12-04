-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointPinJB.jointBridge_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:16:53.543962+00:00
-- url     : https://prove2.me/submissions/0c9b6f7d-4690-409e-9584-789f335193d6

import Mathlib
import Definitions.hex_a4.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPin
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_99.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPinJB
import Theorems.hex_cd.hex_54.Thm_Formalism_L2_SG_Pf_Carrier_JointPinJB_hlocU_of_mem
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_05.hex_f2.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hH2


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPinJB
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointPf
  Formalism.L2.SG.Pf.Carrier.JointQuot Formalism.L2.SG.Pf.Carrier.JointPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier.JointPinJB
theorem _root_.solution (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (hJC : JvConj X) (hZC : ZhatConj X) (hGS : GPosScale X) (hMP : MonoPt X) (hRT : RelTr P sc i0 i0')
    (hMC : MeasConj X) (hOV : OrbVecAt P sc i0 i0') : JointBridge P sc i0 i0' := by
  intro hsc hR hFX hBase hEmb hBuilt νl hνl p w hp hw hG h h' hf v
  have hok : OkPt X u u' w := ⟨hw, hG⟩
  obtain ⟨μRv, hHaar, hQ, hmap⟩ := hνl w hok v
  have hv : h v ∈ HlocU X u v := hlocU_of_mem hf.1 v
  have hv' : h' v ∈ HlocU X u' v := hlocU_of_mem hf.2.1 v
  obtain ⟨hH2, hQ2⟩ := hMC u u' v (h v) (h' v) ((gamW X u u' w) v) hv hv' μRv (νl w v) hHaar hQ
  refine ⟨(h v)⁻¹ * (gamW X u u' w) v * h' v, μRv.map (fun s => (h v)⁻¹ * s * h v),
    (νl w v).map (fun x => (h v)⁻¹ * x), ⟨?_, ?_, hRT hsc hR hFX hBase hEmb w hok h h' hf v, hH2, hQ2⟩, ?_,
    hOV hsc hFX hBase hEmb hBuilt p w hp hok h h' hf v μRv hHaar hmap _⟩
  · rw [hZC u u' 1 v (h v) (h' v) _ hv hv']
    exact hGS u u' v _ (hG v)
  · rw [hZC u u' 1 v (h v) (h' v) _ hv hv']
    exact hMP u u' w hok v
  · intro y
    exact hJC u u' v (h v) (h' v) hv hv' (νl w v) ((gamW X u u' w) v) y
end Formalism.L2.SG.Pf.Carrier.JointPinJB
