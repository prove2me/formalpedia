-- Prove2me | Theorems.hex_1a.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_kappa_quadratic_bound_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.kappa_quadratic_bound_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:19:00.74548+00:00
-- url     : https://prove2.me/theorems/1a242570-8f7c-5565-bd37-c414e8f367ef
-- title:
--   JA: kappa quadratic bound holds
-- statement:
--   The JA construction uses the kappa quadratic bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddDone.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddDone.lean#L14-L15

import Definitions.hex_17.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapShared
import Definitions.hex_ae.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnFinal
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_eb.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeom
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_72.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddScalProof
import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_14.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfBdd
import Definitions.hex_ea.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.kappa_quadratic_bound_holds : JABddKapQQ := by sorry
