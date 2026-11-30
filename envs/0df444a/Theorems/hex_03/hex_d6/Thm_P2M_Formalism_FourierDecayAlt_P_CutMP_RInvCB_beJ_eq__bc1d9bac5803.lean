-- Prove2me | Theorems.hex_03.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:23.659873+00:00
-- url     : https://prove2.me/theorems/03d6731a-2ecd-55d7-9d20-20fea31a6ed3
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP RInv CB be J eq  bc1d9bac5803: P2 M Formalism Fourier Decay Alt P Cut MP RInv CB be J eq  bc1d9bac5803
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP RInv CB be J eq  bc1d9bac5803 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP RInv CB be J eq  bc1d9bac5803 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L558-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L558-L560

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803 (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (J : Fin (r + k) → Fin (2 * r + k + 1)) :
    beJ k r z g J = (((sigF_inv k r).toPerm.sign : ℤ) : ℂ) * (Mr k r (C0' k r z g) (fun l => bvec (J l))).det := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RInvCB».«beJ_eq'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq__bc1d9bac5803
