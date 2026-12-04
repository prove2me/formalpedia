-- Prove2me | Theorems.hex_15.hex_70.Thm_Formalism_FourierDecayAlt_P_CutEXPbSupp_real_of_cs
-- name    : Formalism.FourierDecayAlt.P.CutEXPbSupp.real_of_cs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:43.937934+00:00
-- url     : https://prove2.me/theorems/15707cc6-d0a9-5332-92ee-09d4c8a4217a
-- title:
--   Cut EXPb Supp: real of cs
-- statement:
--   The Cut EXPb Supp construction uses the real of cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L112-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXPbSuppHyp.lean#L112-L112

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

theorem Formalism.FourierDecayAlt.P.CutEXPbSupp.real_of_cs {x : ℝ} (h : (x : ℂ) = 1) : x = 1 := by sorry
