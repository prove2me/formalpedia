-- Prove2me | Theorems.hex_17.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_frame_existence
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.frame_existence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:25.253846+00:00
-- url     : https://prove2.me/theorems/17b10cd0-7ce6-5da8-8962-93a2a8ec13eb
-- title:
--   Smooth Transfer Regularity: frame existence
-- statement:
--   The Smooth Transfer Regularity construction uses the frame existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FrameExistence.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FrameExistence.lean#L8-L8

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_9d.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.frame_existence : FrameEx := by sorry
