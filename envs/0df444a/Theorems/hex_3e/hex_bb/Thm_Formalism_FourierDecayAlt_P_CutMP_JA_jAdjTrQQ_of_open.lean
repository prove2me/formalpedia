-- Prove2me | Theorems.hex_3e.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jAdjTrQQ_of_open
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.jAdjTrQQ_of_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:18:52.101391+00:00
-- url     : https://prove2.me/theorems/3ebb741c-f2cf-5f78-97db-faff2638e32a
-- title:
--   JA: j Adj Tr QQ of open
-- statement:
--   The JA construction uses the j Adj Tr QQ of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAQQOpen.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAQQOpen.lean#L11-L13

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_7d.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQOpen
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
open Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.JA.jAdjTrQQ_of_open (h1 : JDHatOpQQ) (h7 : JABddOpQQ) (h11 : JAStarOp) (h12 : JAGroupAdj) (h13 : JALocCC) :
    JAdjTrQQ := by sorry
