-- Prove2me | Theorems.hex_3b.hex_1a.Thm_Formalism_FourierDecayAlt_P_RealInputsCompactSupport_real_inputs_closed_compact_support_of
-- name    : Formalism.FourierDecayAlt.P.RealInputsCompactSupport.real_inputs_closed_compact_support_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:00:19.203043+00:00
-- url     : https://prove2.me/theorems/3b1a110b-7fef-5521-9126-5622dd4c6af6
-- title:
--   Real Inputs Compact Support: real inputs closed compact support of
-- statement:
--   The Real Inputs Compact Support construction uses the real inputs closed compact support of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RealInputsClosedCompactSupportOf.lean#L75-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RealInputsClosedCompactSupportOf.lean#L75-L116

import Definitions.hex_2c.hex_ff.Def_Formalism_HermitianCurvature_ArchimedeanUniformConstantsCompactSupport
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_b9.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsClosedCompactSupportOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField MeasureTheory Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RealInputsCompactSupport
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJoint
noncomputable section

theorem Formalism.FourierDecayAlt.P.RealInputsCompactSupport.real_inputs_closed_compact_support_of : KB.ArchimedeanUniformConstantsCompactSupport := by sorry
