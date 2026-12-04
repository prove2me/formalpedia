-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinTor.torS_muT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:31.397148+00:00
-- url     : https://prove2.me/submissions/9ef999b8-81f6-4777-85f6-f45d5abaf39f

import Mathlib
import Definitions.hex_c9.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_StandardBesselDatumRescaled
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_e6.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_MuNEqHaarLie
import Theorems.hex_82.hex_bb.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_torS_inv_eq
import Theorems.hex_17.hex_84.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_kaB_pos
import Theorems.hex_1c.hex_bc.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_muT_eq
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
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.CarPinTor
theorem _root_.solution (D : Formalism.BasicNotions.D7) (k r : ℕ) :
    Formalism.L2.SG.LocWSOf.torS (Formalism.L2.SG.LocWSOf.muT D)⁻¹ k r = (Complex.I ^ r) • (dMi k r (kaB D)⁻¹ 1 * tTi k r) := by
  rw [muT_eq, torS_inv_eq _ (inv_pos.mpr (kaB_pos D))]
end Formalism.L2.SG.Pf.Carrier.CarPinTor
