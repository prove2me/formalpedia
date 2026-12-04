-- Prove2me | Theorems.hex_26.hex_83.Thm_Formalism_L2_SG_Pf_Bridge_eN_ne_zero_and_eq_smul_of_unitary_column
-- name    : Formalism.L2.SG.Pf.Bridge.eN_ne_zero_and_eq_smul_of_unitary_column
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:36:35.164888+00:00
-- url     : https://prove2.me/theorems/2683ea6c-87c5-5080-83cc-02d703c83a3d
-- title:
--   Bridge: e N ne zero and eq smul of unitary column
-- statement:
--   The Bridge construction uses the e N ne zero and eq smul of unitary column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L405-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L405-L418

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
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}

theorem Formalism.L2.SG.Pf.Bridge.eN_ne_zero_and_eq_smul_of_unitary_column {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin k) ℂ) {i0 : Fin k}
    {nn : Fin k → ℂ} (h : M *ᵥ Pi.single i0 1 = ((eN nn)⁻¹ : ℂ) • nn) :
    eN nn ≠ 0 ∧ nn = (eN nn : ℂ) • (M *ᵥ Pi.single i0 1) := by sorry
