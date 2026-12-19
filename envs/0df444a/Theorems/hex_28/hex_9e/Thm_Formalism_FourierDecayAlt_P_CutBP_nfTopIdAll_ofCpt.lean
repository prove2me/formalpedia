-- Prove2me | Theorems.hex_28.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutBP_nfTopIdAll_ofCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfTopIdAll_ofCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:44:14.670996+00:00
-- url     : https://prove2.me/theorems/289e9bc7-cffd-59d6-92a0-8ce7c1579925
-- title:
--   Cut BP: nf Top Id All of Cpt
-- statement:
--   The Cut BP construction uses the nf Top Id All of Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1721-L1773
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1721-L1773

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

theorem Formalism.FourierDecayAlt.P.CutBP.nfTopIdAll_ofCpt :
  Formalism.FourierDecayAlt.P5.ThmPActualCpt →
    Formalism.FourierDecayAlt.P.CutBP.NFTopDomAll →
      Formalism.FourierDecayAlt.P.CutBP.NFPolFormAllCpt →
        Formalism.FourierDecayAlt.P.CutBP.NFPairPtwAll →
          Formalism.FourierDecayAlt.P.CutBP.NFBetaLimAll → Formalism.FourierDecayAlt.P.CutBP.NFTopIdAll := by sorry
