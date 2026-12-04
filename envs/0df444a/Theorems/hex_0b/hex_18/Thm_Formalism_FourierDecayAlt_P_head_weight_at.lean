-- Prove2me | Theorems.hex_0b.hex_18.Thm_Formalism_FourierDecayAlt_P_head_weight_at
-- name    : Formalism.FourierDecayAlt.P.head_weight_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:48.902219+00:00
-- url     : https://prove2.me/theorems/0b181b12-5f1b-58fc-85ed-959d5b1fa391
-- title:
--   P: head weight at
-- statement:
--   The P construction uses the head weight at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAt.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAt.lean#L6-L9

import Definitions.hex_1e.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAtOfExists
import Definitions.hex_fc.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTypesAtOfWeight
import Definitions.hex_be.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.head_weight_at : PBI.HeadWeightAt := by sorry
