-- Prove2me | Theorems.hex_0d.hex_be.Thm_Formalism_FourierDecayAlt_P_S3dx4_gv_closed
-- name    : Formalism.FourierDecayAlt.P.S3dx4.gv_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:56:03.039974+00:00
-- url     : https://prove2.me/theorems/0dbee75e-ea31-494b-8f1f-0d79f0fbf699
-- title:
--   S3dx4: gv closed
-- statement:
--   The S3dx4 construction uses the gv closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CkOnZeroOfContOn.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CkOnZeroOfContOn.lean#L14-L17

import Definitions.hex_4d.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaContOn
import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CkOnZeroOfContOn
import Theorems.hex_02.hex_94.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData

theorem Formalism.FourierDecayAlt.P.S3dx4.gv_closed (k r : ℕ) : IsClosed (B.GV k r) := by sorry
