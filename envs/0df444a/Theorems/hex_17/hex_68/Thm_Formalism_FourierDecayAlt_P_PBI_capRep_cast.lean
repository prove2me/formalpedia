-- Prove2me | Theorems.hex_17.hex_68.Thm_Formalism_FourierDecayAlt_P_PBI_capRep_cast
-- name    : Formalism.FourierDecayAlt.P.PBI.capRep_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:25:13.125963+00:00
-- url     : https://prove2.me/theorems/17685235-3e44-5707-995c-fadb50ef83ff
-- title:
--   PBI: cap Rep cast
-- statement:
--   The PBI construction uses the cap Rep cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetCornerMatrixLevelZero.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetCornerMatrixLevelZero.lean#L27-L31

import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.capRep_cast {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] {a b m : ℕ} (h : a = b)
    (π : Q.Mx k b → (Wp →L[ℂ] Wp)) (Bs : Fin m → Fin (2 * a + k + 1) → ℂ) (w : ℂ) (v : Wp) :
    Q.capRep k a (fun y => π (D.castM h y)) Bs w v = Q.capRep k b π (fun c => D.castV h (Bs c)) w v := by sorry
