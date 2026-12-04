-- Prove2me | Theorems.hex_35.hex_a4.Thm_Formalism_FourierDecayAlt_P_WordCorrespondence_fnVal_lift
-- name    : Formalism.FourierDecayAlt.P.WordCorrespondence.fnVal_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:45:02.113076+00:00
-- url     : https://prove2.me/theorems/35a439bb-894c-5071-b057-3b9597281678
-- title:
--   Word Correspondence: fn Val lift
-- statement:
--   The Word Correspondence construction uses the fn Val lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FnValLift.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FnValLift.lean#L53-L56

import Definitions.hex_90.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ArelStar
import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_42.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnValLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordCorrespondence
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}

theorem Formalism.FourierDecayAlt.P.WordCorrespondence.fnVal_lift (z z' : Fin (2 * r' + k + 1) → ℂ) (j : Fin 6) (g : Mx k r') :
    fnVal k (i + r') (liftVec k i r' z) (liftVec k i r' z') j (ιLev k i r' g) = fnVal k r' z z' j g := by sorry
