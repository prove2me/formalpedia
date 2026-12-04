-- Prove2me | Theorems.hex_20.hex_48.Thm_Formalism_L2_SG_Pf_Carrier_uMat_unitary
-- name    : Formalism.L2.SG.Pf.Carrier.uMat_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:14.595511+00:00
-- url     : https://prove2.me/theorems/20483dad-84f4-5a91-9ed4-c7afddb9efef
-- title:
--   Carrier: u Mat unitary
-- statement:
--   The Carrier construction uses the u Mat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeOf.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeOf.lean#L27-L28

import Mathlib
import Definitions.hex_ac.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBridge
import Definitions.hex_a0.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInOf
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_1e.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOf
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
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {n : ℕ} {ε : Fin n → Bool}

theorem Formalism.L2.SG.Pf.Carrier.uMat_unitary (a : Formalism.REAL.UJ ε) :
    (Formalism.MainNotions.S.uMat a)ᴴ * Formalism.REAL.Jm ε * Formalism.MainNotions.S.uMat a = Formalism.REAL.Jm ε := by sorry
