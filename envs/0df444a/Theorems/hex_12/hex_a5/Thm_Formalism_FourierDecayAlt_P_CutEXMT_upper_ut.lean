-- Prove2me | Theorems.hex_12.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutEXMT_upper_ut
-- name    : Formalism.FourierDecayAlt.P.CutEXMT.upper_ut
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:34:25.626059+00:00
-- url     : https://prove2.me/theorems/12a57aeb-b1b3-57e5-8efb-482ed6bae75e
-- title:
--   Cut EXMT: upper ut
-- statement:
--   The Cut EXMT construction uses the upper ut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTC.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTC.lean#L22-L25

import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXMT.upper_ut (v : G.UT n → ℂ) : G.upper v ∈ C2.UTset n := by sorry
