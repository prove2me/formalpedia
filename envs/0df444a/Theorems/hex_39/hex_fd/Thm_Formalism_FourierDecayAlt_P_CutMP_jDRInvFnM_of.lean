-- Prove2me | Theorems.hex_39.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRInvFnM_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.jDRInvFnM_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:57.071955+00:00
-- url     : https://prove2.me/theorems/39fd0d9e-0fe6-5498-9499-8194b870d0ac
-- title:
--   Cut MP: j DRInv Fn M of
-- statement:
--   The Cut MP construction uses the j DRInv Fn M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvMain.lean#L203-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvMain.lean#L203-L231

import Definitions.hex_fb.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCov
import Definitions.hex_91.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B RInvCov
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.jDRInvFnM_of (hA : RInvAlphaM) (hAL : RInvAlphaLeftM) (hB : RInvBetaM) : JDRInvFnM := by sorry
