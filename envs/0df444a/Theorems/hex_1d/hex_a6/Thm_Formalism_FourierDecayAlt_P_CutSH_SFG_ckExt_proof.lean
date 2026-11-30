-- Prove2me | Theorems.hex_1d.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_ckExt_proof
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.ckExt_proof
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:14:14.727139+00:00
-- url     : https://prove2.me/theorems/1da6cf81-3260-57d0-aff8-04b24a1c2e81
-- title:
--   SFG: ck Ext proof
-- statement:
--   The SFG construction uses the ck Ext proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGCkExt.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGCkExt.lean#L15-L48

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_2b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGCkExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.ckExt_proof : CkExt := by sorry
