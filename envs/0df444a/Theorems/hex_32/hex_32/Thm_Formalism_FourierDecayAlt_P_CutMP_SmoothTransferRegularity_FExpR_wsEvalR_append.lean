-- Prove2me | Theorems.hex_32.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpR_wsEvalR_append
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR.wsEvalR_append
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:27:18.900532+00:00
-- url     : https://prove2.me/theorems/3232d8cf-1ab7-55c1-9b7f-0a6ef04c7831
-- title:
--   FExp R: ws Eval R append
-- statement:
--   The FExp R construction uses the ws Eval R append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightGeneratorWordEvaluation.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightGeneratorWordEvaluation.lean#L68-L70

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_d6.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightGeneratorWordEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpR.wsEvalR_append (a b : List (Polynomial ℂ × List (B.Mat k r))) (u : ℂ) (f : B.Mat k r → E)
    (x : B.Mat k r) : wsEvalR (a ++ b) u f x = wsEvalR a u f x + wsEvalR b u f x := by sorry
