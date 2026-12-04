-- Prove2me | Theorems.hex_1d.hex_13.Thm_P2M_Formalism_L2_SG_Pf_Bridge_tz_Qi__5e7fb02788da
-- name    : P2M_Formalism_L2_SG_Pf_Bridge_tz_Qi__5e7fb02788da
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:18.169509+00:00
-- url     : https://prove2.me/theorems/1d13b769-454c-51a8-811c-bad69376dc96
-- title:
--   P2 M Formalism L2 SG Pf Bridge tz Qi  5e7fb02788da: P2 M Formalism L2 SG Pf Bridge tz Qi  5e7fb02788da
-- statement:
--   The P2 M Formalism L2 SG Pf Bridge tz Qi  5e7fb02788da construction uses the P2 M Formalism L2 SG Pf Bridge tz Qi  5e7fb02788da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L283-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L283-L291

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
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

theorem P2M_Formalism_L2_SG_Pf_Bridge_tz_Qi__5e7fb02788da (hT : TrHyp F Qm Qim c) : Formalism.QuantumDeterminants.Tz k r (Qim *ᵥ F.z) = F.T := by sorry

alias «Formalism».«L2».«SG».«Pf».«Bridge».«tz_Qi'» := P2M_Formalism_L2_SG_Pf_Bridge_tz_Qi__5e7fb02788da
