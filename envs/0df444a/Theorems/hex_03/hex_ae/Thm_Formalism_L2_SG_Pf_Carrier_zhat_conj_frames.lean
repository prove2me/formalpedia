-- Prove2me | Theorems.hex_03.hex_ae.Thm_Formalism_L2_SG_Pf_Carrier_zhat_conj_frames
-- name    : Formalism.L2.SG.Pf.Carrier.zhat_conj_frames
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:36.736036+00:00
-- url     : https://prove2.me/theorems/03ae01c3-f4ac-5d0d-ad15-b0e0f780518d
-- title:
--   Carrier: zhat conj frames
-- statement:
--   The Carrier construction uses the zhat conj frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeOrbVecAt.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeOrbVecAt.lean#L22-L29

import Mathlib
import Definitions.hex_c6.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVec
import Definitions.hex_1e.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOf
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_84.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVecAt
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
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {n : ℕ} {ε : Fin n → Bool} {r : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.zhat_conj_frames {f f' : Fin (r + 1) → Fin n → ℂ} {G H Hi H' : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) (hHi : H * Hi = 1)
    (hf : ∀ a, H *ᵥ f a = f a) (hf' : ∀ b, H' *ᵥ f' b = f' b) :
    RealObj.Zhat ε f f' (Hi * G * H') = RealObj.Zhat ε f f' G := by sorry
