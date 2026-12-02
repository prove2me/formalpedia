-- Prove2me | Theorems.hex_06.hex_20.Thm_Formalism_FourierDecayAlt_P_TLC_om_complete
-- name    : Formalism.FourierDecayAlt.P.TLC.om_complete
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:14.35285+00:00
-- url     : https://prove2.me/theorems/0620299a-83ef-5851-a4aa-bccd5bc5f8f3
-- title:
--   TLC: om complete
-- statement:
--   The TLC construction uses the om complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMulVecOfFixedVector.lean#L130-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InvMulVecOfFixedVector.lean#L130-L233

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

theorem Formalism.FourierDecayAlt.P.TLC.om_complete {z' : Fin (2 * r + k + 1) → ℂ} (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    {B0 : Fin k → Fin (2 * r + k + 1) → ℂ} (hB : Q.IsFrameOf k r [z'] B0) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : inWb k r v) (hvz : herm (Hpk k r) v z' = 0) : ∑ j, herm (Hpk k r) v (B0 j) • B0 j = v := by sorry
