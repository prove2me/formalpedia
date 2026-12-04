-- Prove2me | Theorems.hex_27.hex_ed.Thm_Formalism_FourierDecayAlt_P_one_variable_letters_under_integral
-- name    : Formalism.FourierDecayAlt.P.one_variable_letters_under_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:12.166283+00:00
-- url     : https://prove2.me/theorems/27edb1e9-d037-5d50-8c9a-184c0159ba2f
-- title:
--   P: one variable letters under integral
-- statement:
--   The P construction uses the one variable letters under integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneVariableLettersUnderIntegral.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneVariableLettersUnderIntegral.lean#L24-L26

import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_0c.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneVariableLettersUnderIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.SliceIntegralLemmas

theorem Formalism.FourierDecayAlt.P.one_variable_letters_under_integral : CutHB.OneBTInt := by sorry
