-- Prove2me | Theorems.hex_2d.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_right_capelli_as_generators
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_capelli_as_generators
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:49:11.412846+00:00
-- url     : https://prove2.me/theorems/2dff0f59-e8a0-5acf-8054-84bcb75a366b
-- title:
--   Smooth Transfer Regularity: right capelli as generators
-- statement:
--   The Smooth Transfer Regularity construction uses the right capelli as generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCapelliAsGenerators.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCapelliAsGenerators.lean#L26-L30

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_bb.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCapelliAsGenerators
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_capelli_as_generators : CapRAsGens := by sorry
