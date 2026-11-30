-- Prove2me | Theorems.hex_41.hex_c7.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_unipotent_measure_left_invariant
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.unipotent_measure_left_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:50:43.851313+00:00
-- url     : https://prove2.me/theorems/41c75e93-bb97-5337-93e6-b81cb7c2af70
-- title:
--   Left Fubini Lemmas: unipotent measure left invariant
-- statement:
--   The Left Fubini Lemmas construction uses the unipotent measure left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L55-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean#L55-L89

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.unipotent_measure_left_invariant : MuNLeft := by sorry
