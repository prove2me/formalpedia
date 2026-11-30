-- Prove2me | Theorems.hex_2e.hex_5f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_mul_bvec__ab3d110fee4c
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_mul_bvec__ab3d110fee4c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:20.937134+00:00
-- url     : https://prove2.me/theorems/2e5fa046-bfa4-5112-a7d1-fd18127c450a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP RInv CB herm mul bvec  ab3d110fee4c: P2 M Formalism Fourier Decay Alt P Cut MP RInv CB herm mul bvec  ab3d110fee4c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP RInv CB herm mul bvec  ab3d110fee4c construction uses the P2 M Formalism Fourier Decay Alt P Cut MP RInv CB herm mul bvec  ab3d110fee4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L276-L286

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_mul_bvec__ab3d110fee4c (H g s : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (c : Fin (2 * r + k + 1))
    (w : Fin (2 * r + k + 1) → ℂ) :
    herm H ((g * s) *ᵥ bvec c) w = ∑ d, s d c * herm H (g *ᵥ bvec d) w := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RInvCB».«herm_mul_bvec'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_mul_bvec__ab3d110fee4c
