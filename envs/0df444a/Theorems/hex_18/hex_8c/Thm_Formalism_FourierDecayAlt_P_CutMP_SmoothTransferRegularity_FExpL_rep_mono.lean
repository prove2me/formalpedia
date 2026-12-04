-- Prove2me | Theorems.hex_18.hex_8c.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_rep_mono
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.rep_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:33:08.314017+00:00
-- url     : https://prove2.me/theorems/188c884b-dc38-5825-87ad-9cf9de6670bc
-- title:
--   FExp L: rep mono
-- statement:
--   The FExp L construction uses the rep mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L20-L23

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
import Theorems.hex_07.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_mono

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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.rep_mono {m m' : ℕ∞} (hmm : m ≤ m') {O : Set (B.Mat k r)} {φ : B.Mat k r → E} (h : Rep m' O φ) :
    Rep m O φ := by sorry
