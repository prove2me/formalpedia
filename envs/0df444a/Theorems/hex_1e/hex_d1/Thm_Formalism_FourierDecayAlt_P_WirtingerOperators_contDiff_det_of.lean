-- Prove2me | Theorems.hex_1e.hex_d1.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiff_det_of
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.contDiff_det_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:14.185971+00:00
-- url     : https://prove2.me/theorems/1ed1476a-8bde-57da-8f93-293668976480
-- title:
--   Wirtinger Operators: cont Diff det of
-- statement:
--   The Wirtinger Operators construction uses the cont Diff det of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L108-L113

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.contDiff_det_of {j m : ℕ} (M : MJ j → Matrix (Fin m) (Fin m) ℂ) (hM : ∀ a b, ContDiff ℝ ∞ fun Z => M Z a b) :
    ContDiff ℝ ∞ fun Z => (M Z).det := by sorry
