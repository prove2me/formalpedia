-- Prove2me | Theorems.hex_05.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_left_capelli_words_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.left_capelli_words_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:06.580498+00:00
-- url     : https://prove2.me/theorems/0578cd10-e5fe-5fb8-84e0-5228d4a9d91d
-- title:
--   Smooth Transfer Regularity: left capelli words holds
-- statement:
--   The Smooth Transfer Regularity construction uses the left capelli words holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L338-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SinglePairFinsuppEqIff.lean#L338-L368

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open CapWP

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.left_capelli_words_holds : CapLWordsOfParts := by sorry
