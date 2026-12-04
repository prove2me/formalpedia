-- Prove2me | Theorems.hex_44.hex_70.Thm_Formalism_FourierDecayAlt_P_CutSE_IbTInvPf_lift_zero_one
-- name    : Formalism.FourierDecayAlt.P.CutSE.IbTInvPf.lift_zero_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:20:17.844394+00:00
-- url     : https://prove2.me/theorems/4470edf1-0e72-51b7-859c-b2476b87111f
-- title:
--   Ib TInv Pf: lift zero one
-- statement:
--   The Ib TInv Pf construction uses the lift zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEIbTInv.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEIbTInv.lean#L38-L42

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_85.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEIbTInv
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt.Wd
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.FourierDecayAlt.P.CutSE.IbTInvPf
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.CutSE.IbTInvPf.lift_zero_one : (lift0 (1 : M2 A) : M2 (SlopeTestRemainingChoices S A)) = 1 := by sorry
