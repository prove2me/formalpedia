-- Prove2me | Theorems.hex_1d.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of_topCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_topCpt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T23:44:01.194305+00:00
-- url     : https://prove2.me/theorems/1da198f3-5a59-5feb-bc9c-dfe05d731d0d
-- title:
--   Cut BP: nf Pol Form All of top Cpt
-- statement:
--   The Cut BP construction uses the nf Pol Form All of top Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1998-L2047
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1998-L2047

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

theorem Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_topCpt :
  Formalism.FourierDecayAlt.P.CutBP.TopDMeasCpt →
    Formalism.FourierDecayAlt.P.CutBP.NFApxDomAll → Formalism.FourierDecayAlt.P.CutBP.NFPolFormAllCpt := by sorry
