-- Prove2me | Theorems.hex_31.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMK_mkTop_of_avgs
-- name    : Formalism.FourierDecayAlt.P.CutMK.mkTop_of_avgs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:54.971339+00:00
-- url     : https://prove2.me/theorems/3105c70b-bda6-5590-a021-8d47e3ae566f
-- title:
--   Cut MK: mk Top of avgs
-- statement:
--   The Cut MK construction uses the mk Top of avgs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMKTop.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMKTop.lean#L53-L53

import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMK

theorem Formalism.FourierDecayAlt.P.CutMK.mkTop_of_avgs (hR : RightAvg) (hL : LeftAvg) : CutEX.MkTop := by sorry
