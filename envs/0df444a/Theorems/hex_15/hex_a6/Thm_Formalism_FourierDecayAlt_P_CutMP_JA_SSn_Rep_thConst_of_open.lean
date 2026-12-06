-- Prove2me | Theorems.hex_15.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_thConst_of_open
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.thConst_of_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:54.620243+00:00
-- url     : https://prove2.me/theorems/15a636f7-741a-506a-a76b-8b17ad9e29e9
-- title:
--   Rep: th Const of open
-- statement:
--   The Rep construction uses the th Const of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepTop.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnRepTop.lean#L14-L18

import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_5a.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCoreAsm
import Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
import Definitions.hex_3e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsmS
import Definitions.hex_37.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepPolyFinish
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_0a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSF
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
import Definitions.hex_77.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.thConst_of_open (hMC : Core.TC.ModConst) (hLN : Core.TC.LineNonzero)
    (hPoly : Core.TC.PolyRadial ∨ Core.TC.PolyRadialS) : Core.ThConst := by sorry
