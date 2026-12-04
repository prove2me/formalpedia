-- Prove2me | Theorems.hex_1b.hex_44.Thm_Formalism_L2_SG_Pf_Bridge_wc_inv
-- name    : Formalism.L2.SG.Pf.Bridge.wc_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:08:11.885376+00:00
-- url     : https://prove2.me/theorems/1b44c917-fefa-5351-a284-cdcb17fd4dad
-- title:
--   Bridge: wc inv
-- statement:
--   The Bridge construction uses the wc inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L86-L95

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)

theorem Formalism.L2.SG.Pf.Bridge.wc_inv {H Hi : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε)
    (hHi : H * Hi = 1)
    (he : ∀ a, H *ᵥ F.e a = F.e a) (hf : ∀ a, H *ᵥ F.fd a = F.fd a) (hz : H *ᵥ F.z = F.z) (w : Fin n → ℂ) :
    wc F (Hi *ᵥ w) = (mW F H)ᴴ *ᵥ wc F w := by sorry
