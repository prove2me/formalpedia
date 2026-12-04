-- Prove2me | Theorems.hex_08.hex_da.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_hpk_zero
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.hpk_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:44.7134+00:00
-- url     : https://prove2.me/theorems/08dae057-5422-5e57-b3de-530c07e1184a
-- title:
--   Cut EXPb Supp: hpk zero
-- statement:
--   The Cut EXPb Supp construction uses the hpk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSupp2.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSupp2.lean#L13-L18

import Definitions.hex_b2.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppOrbit
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_53.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSupp2
import Theorems.hex_ac.hex_b5.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpk_zero
import Theorems.hex_f8.hex_57.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpk_zero
import Theorems.hex_2f.hex_21.Thm_Formalism_FourierDecayAlt_Q_TPresLie_hpk_zero
import Theorems.hex_51.hex_3a.Thm_QmCapCommW_hpk_zero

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

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.hpk_zero (k : ℕ) : Hpk k 0 = diagonal (dS (2 * 0 + k)) := by sorry
