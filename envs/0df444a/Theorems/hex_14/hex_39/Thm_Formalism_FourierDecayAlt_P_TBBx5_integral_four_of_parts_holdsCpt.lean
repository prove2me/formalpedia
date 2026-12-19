-- Prove2me | Theorems.hex_14.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx5_integral_four_of_parts_holdsCpt
-- name    : Formalism.FourierDecayAlt.P.TBBx5.integral_four_of_parts_holdsCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:44:09.498616+00:00
-- url     : https://prove2.me/theorems/1439a24f-d0f8-59f2-a968-d9dce556d89f
-- title:
--   TBBx5: integral four of parts holds Cpt
-- statement:
--   The TBBx5 construction uses the integral four of parts holds Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L142-L144

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.TBBx5.integral_four_of_parts_holdsCpt : IntegralFourFromComponentsCpt := by sorry
