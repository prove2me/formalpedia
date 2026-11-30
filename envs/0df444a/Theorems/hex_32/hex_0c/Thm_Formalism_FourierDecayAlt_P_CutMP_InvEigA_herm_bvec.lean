-- Prove2me | Theorems.hex_32.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_herm_bvec
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEigA.herm_bvec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:07.921618+00:00
-- url     : https://prove2.me/theorems/320c2365-22ab-5cee-8f96-5c1434fe5969
-- title:
--   Inv Eig A: herm bvec
-- statement:
--   The Inv Eig A construction uses the herm bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L143-L146

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
import Theorems.hex_8d.hex_18.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_bvec
import Theorems.hex_2c.hex_e0.Thm_Formalism_FourierDecayAlt_P_B2x9_S1_herm_bvec
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_56.hex_58.Thm_PI_IsotropicReflections_herm_bvec
import Theorems.hex_38.hex_7f.Thm_PI_StabPairsW_herm_bvec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
variable {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEigA.herm_bvec (z' : Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1)) :
    herm (Hpk k r) (bvec x) z' = (star z' ᵥ* Hpk k r) x := by sorry
