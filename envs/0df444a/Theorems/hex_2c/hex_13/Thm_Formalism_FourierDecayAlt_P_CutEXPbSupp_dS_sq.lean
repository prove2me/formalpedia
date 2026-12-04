-- Prove2me | Theorems.hex_2c.hex_13.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_dS_sq
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:59.814143+00:00
-- url     : https://prove2.me/theorems/2c1361fb-15c5-5f80-be9f-4cda49823728
-- title:
--   Cut EXPb Supp: d S sq
-- statement:
--   The Cut EXPb Supp construction uses the d S sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L57-L59

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_bd.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSuppHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXPbSupp
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.dS_sq : diagonal (dS m) * diagonal (dS m) = 1 := by sorry
