-- Prove2me | Theorems.hex_14.hex_89.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_inv_mem__5fe93c280080
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_inv_mem__5fe93c280080
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:35.092157+00:00
-- url     : https://prove2.me/theorems/1489959e-270a-544a-b22a-ac3feaee138c
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh inv mem  5fe93c280080: P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh inv mem  5fe93c280080
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh inv mem  5fe93c280080 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh inv mem  5fe93c280080 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L407-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L407-L415

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_inv_mem__5fe93c280080 {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ UH (Hpk k r)) :
    a⁻¹ ∈ UH (Hpk k r) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RInvCB».«uh_inv_mem'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_inv_mem__5fe93c280080
