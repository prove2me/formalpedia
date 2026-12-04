-- Prove2me | Theorems.hex_13.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_capelli_vector_as_generators
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.capelli_vector_as_generators
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:33:28.034709+00:00
-- url     : https://prove2.me/theorems/13d1de53-f3dd-5ae9-abee-c0dcac9a4b84
-- title:
--   Smooth Transfer Regularity: capelli vector as generators
-- statement:
--   The Smooth Transfer Regularity construction uses the capelli vector as generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorAsGenerators.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliVectorAsGenerators.lean#L28-L32

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_49.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliVectorAsGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.capelli_vector_as_generators : CVAsGens := by sorry
