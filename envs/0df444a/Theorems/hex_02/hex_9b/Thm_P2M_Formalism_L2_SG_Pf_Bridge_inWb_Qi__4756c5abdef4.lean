-- Prove2me | Theorems.hex_02.hex_9b.Thm_P2M_Formalism_L2_SG_Pf_Bridge_inWb_Qi__4756c5abdef4
-- name    : P2M_Formalism_L2_SG_Pf_Bridge_inWb_Qi__4756c5abdef4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:39.640618+00:00
-- url     : https://prove2.me/theorems/029b90af-322e-5fdb-9a6c-84ea568827da
-- title:
--   P2 M Formalism L2 SG Pf Bridge in Wb Qi  4756c5abdef4: P2 M Formalism L2 SG Pf Bridge in Wb Qi  4756c5abdef4
-- statement:
--   The P2 M Formalism L2 SG Pf Bridge in Wb Qi  4756c5abdef4 construction uses the P2 M Formalism L2 SG Pf Bridge in Wb Qi  4756c5abdef4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L225-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L225-L240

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

theorem P2M_Formalism_L2_SG_Pf_Bridge_inWb_Qi__4756c5abdef4 (hT : TrHyp F Qm Qim c) (w : Fin n → ℂ) (hwe : ∀ a, hJ ε (F.e a) w = 0)
    (hwf : ∀ a, hJ ε (F.fd a) w = 0) : Formalism.QuantumDeterminants.inWb k r (Qim *ᵥ w) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Bridge».«inWb_Qi'» := P2M_Formalism_L2_SG_Pf_Bridge_inWb_Qi__4756c5abdef4
