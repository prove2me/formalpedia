-- Prove2me | Theorems.hex_47.hex_78.Thm_Formalism_FourierDecayAlt_P_DiagonalScalarMatrices_capRep_lift_cast
-- name    : Formalism.FourierDecayAlt.P.DiagonalScalarMatrices.capRep_lift_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:34:31.716728+00:00
-- url     : https://prove2.me/theorems/47784d4b-0810-53f2-a8c0-80a4e822f386
-- title:
--   Diagonal Scalar Matrices: cap Rep lift cast
-- statement:
--   The Diagonal Scalar Matrices construction uses the cap Rep lift cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CastVMulVecLift.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CastVMulVecLift.lean#L37-L43

import Definitions.hex_2a.hex_35.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DwPt
import Definitions.hex_d4.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GenCapRepIntertwine
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DiagonalScalarMatrices
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.DiagonalScalarMatrices.capRep_lift_cast {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] {i r' n m : ℕ} (hn : i + r' = n)
    (π0 : Mx k n → (Wp →L[ℂ] Wp)) (Bs : Fin m → Fin (2 * r' + k + 1) → ℂ) (w : ℂ) (v : Wp) :
    capRep k n π0 (fun c => D.castV hn (liftVec k i r' (Bs c))) w v =
      capRep k r' (fun y => π0 (D.castM hn (ιLev k i r' y))) Bs w v := by sorry
