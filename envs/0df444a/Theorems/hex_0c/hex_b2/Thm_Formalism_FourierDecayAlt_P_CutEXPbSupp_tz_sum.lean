-- Prove2me | Theorems.hex_0c.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_tz_sum
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.tz_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:42.535505+00:00
-- url     : https://prove2.me/theorems/0cb2f160-7ded-5a0d-8c0f-53f0302d8557
-- title:
--   Cut EXPb Supp: tz sum
-- statement:
--   The Cut EXPb Supp construction uses the tz sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSupp2.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSupp2.lean#L20-L36

import Definitions.hex_b2.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppOrbit
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_53.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSupp2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbSupp

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.tz_sum (k : ℕ) (z : Fin (2 * 0 + k + 1) → ℂ) :
    ∑ i : Fin (2 * 0 + k), ‖z i.castSucc‖ ^ 2 = ‖z (Fin.last _)‖ ^ 2 - Tz k 0 z := by sorry
