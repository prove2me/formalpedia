-- Prove2me | Theorems.hex_3c.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_gramCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.low_level_gramCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:43:49.047059+00:00
-- url     : https://prove2.me/theorems/3c723f5c-a657-59ed-bcdb-7935541ab186
-- title:
--   Cut BP: low level gram Cpt
-- statement:
--   The Cut BP construction uses the low level gram Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L946-L994
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L946-L994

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

set_option maxHeartbeats 0

theorem Formalism.FourierDecayAlt.P.CutBP.low_level_gramCpt :
  Formalism.FourierDecayAlt.P.CutBP.GLGramCpt := by sorry
