-- Prove2me | Theorems.hex_01.hex_ef.Thm_Formalism_L2_SG_Pf_Bridge_Qi_e
-- name    : Formalism.L2.SG.Pf.Bridge.Qi_e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:50:54.256846+00:00
-- url     : https://prove2.me/theorems/01eff69f-7a7f-5535-a19c-2f80da0f7859
-- title:
--   Bridge: Qi e
-- statement:
--   The Bridge construction uses the Qi e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L188-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L188-L192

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
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}
variable {F} {c : Fin r → ℂ}

theorem Formalism.L2.SG.Pf.Bridge.Qi_e (hT : TrHyp F Qm Qim c) (a : Fin r) : Qim *ᵥ F.e a = (c a)⁻¹ • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r a) := by sorry
