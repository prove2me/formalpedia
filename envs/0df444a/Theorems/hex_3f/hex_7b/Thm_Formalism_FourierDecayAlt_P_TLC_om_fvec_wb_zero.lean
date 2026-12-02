-- Prove2me | Theorems.hex_3f.hex_7b.Thm_Formalism_FourierDecayAlt_P_TLC_om_fvec_wb_zero
-- name    : Formalism.FourierDecayAlt.P.TLC.om_fvec_wb_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:03:41.129148+00:00
-- url     : https://prove2.me/theorems/3f7bbf74-5135-5c11-9ffe-85e3e76a52b3
-- title:
--   TLC: om fvec wb zero
-- statement:
--   The TLC construction uses the om fvec wb zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMulVecOfFixedVector.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMulVecOfFixedVector.lean#L102-L114

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLC.om_fvec_wb_zero (z' : Fin (2 * r + k + 1) → ℂ) {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w)
    (hz'w : herm (Hpk k r) w z' = 0) (b : Fin (r + 1)) : herm (Hpk k r) (fvec k r z' b) w = 0 := by sorry
