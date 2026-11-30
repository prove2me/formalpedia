-- Prove2me | Theorems.hex_17.hex_e3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:00:17.605312+00:00
-- url     : https://prove2.me/theorems/17e39f1c-9c64-50d0-b506-9366e84dd758
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP RInv CB inv mul self  c67bd83bcd03: P2 M Formalism Fourier Decay Alt P Cut MP RInv CB inv mul self  c67bd83bcd03
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP RInv CB inv mul self  c67bd83bcd03 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP RInv CB inv mul self  c67bd83bcd03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L231-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L231-L232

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03 {S : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hS : S ∈ UH (Hpk k r)) :
    S⁻¹ * S = 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RInvCB».«inv_mul_self'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03
