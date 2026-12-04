-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.changeVar_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:33.341488+00:00
-- url     : https://prove2.me/submissions/92d2ac99-305e-4621-97a8-a1d9aaeefbc6

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Theorems.hex_cf.hex_31.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_cv_inst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
namespace Formalism.L2.SG.Pf.Carrier.EnergyCV
theorem _root_.solution {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word} (P : Parts X u u')
    (hr : P.S.G.r = D.R.rS) (hg : 0 < P.S.g) : ChangeVar P hr := by
  intro hk hT v F _
  have hg' : (0 : ℝ) < P.S.g := by exact_mod_cast hg
  have hlam : ∀ a, 0 < lamA P a := fun a => by unfold lamA; positivity
  rw [(hT v).1, (hT v).2]
  unfold K0
  rw [hk]
  exact cv_inst u u' P.S.G.r hr (lamA P) hlam F
end Formalism.L2.SG.Pf.Carrier.EnergyCV
