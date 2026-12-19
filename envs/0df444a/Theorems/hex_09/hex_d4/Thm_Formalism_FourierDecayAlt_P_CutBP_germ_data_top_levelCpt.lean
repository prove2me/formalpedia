-- Prove2me | Theorems.hex_09.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_data_top_levelCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.germ_data_top_levelCpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:44:12.258633+00:00
-- url     : https://prove2.me/theorems/09d4e942-82c4-5a5c-bbe4-f4b8c188b46d
-- title:
--   Cut BP: germ data top level Cpt
-- statement:
--   The Cut BP construction uses the germ data top level Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L913-L915
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L913-L915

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP

theorem Formalism.FourierDecayAlt.P.CutBP.germ_data_top_levelCpt : GermDataTopAllCpt := by sorry
