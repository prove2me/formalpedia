-- Prove2me | Theorems.hex_0b.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddKapQQ_of_kapRealiser
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_kapRealiser
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:19.056542+00:00
-- url     : https://prove2.me/theorems/0b7b6feb-3aa5-5eee-8681-1c43a4c3902f
-- title:
--   JA: j ABdd Kap QQ of kap Realiser
-- statement:
--   The JA construction uses the j ABdd Kap QQ of kap Realiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKapAsm.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKapAsm.lean#L14-L44

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_e6.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddGen
import Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_kapRealiser (hR : KapRealiser) : JABddKapQQ := by sorry
