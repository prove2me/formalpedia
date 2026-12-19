-- Prove2me | Theorems.hex_03.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutBP_top_identity_of_domination_limitsCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limitsCpt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T23:44:12.536331+00:00
-- url     : https://prove2.me/theorems/033b56c0-5bda-5df6-8247-0b817f6ad956
-- title:
--   Cut BP: top identity of domination limits Cpt
-- statement:
--   The Cut BP construction uses the top identity of domination limits Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L2050-L2101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L2050-L2101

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

theorem Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limitsCpt :
  Formalism.FourierDecayAlt.P5.ThmPActualCpt →
    Formalism.FourierDecayAlt.P.CutBP.NFTopDomAll →
      Formalism.FourierDecayAlt.P.CutBP.NFPolFormAllCpt →
        Formalism.FourierDecayAlt.P.CutBP.NFBetaLimAll → Formalism.FourierDecayAlt.P.CutBP.NFTopIdAll := by sorry
