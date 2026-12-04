-- Prove2me | Theorems.hex_04.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_graded_truncation_action_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.GA.graded_truncation_action_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:20.452342+00:00
-- url     : https://prove2.me/theorems/04b70939-9129-5e4d-b751-e301a9d9ad0e
-- title:
--   GA: graded truncation action holds
-- statement:
--   The GA construction uses the graded truncation action holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGACutGraded.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGACutGraded.lean#L11-L16

import Definitions.hex_61.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGCut
import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_51.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGACutGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.GA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.GA.graded_truncation_action_holds : GACutGraded := by sorry
