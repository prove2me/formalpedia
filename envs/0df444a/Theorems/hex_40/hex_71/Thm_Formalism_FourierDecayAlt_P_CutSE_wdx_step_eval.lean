-- Prove2me | Theorems.hex_40.hex_71.Thm_Formalism_FourierDecayAlt_P_CutSE_wdx_step_eval
-- name    : Formalism.FourierDecayAlt.P.CutSE.wdx_step_eval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:15.295642+00:00
-- url     : https://prove2.me/theorems/407158e5-f9c4-5ed8-ae49-683732db536b
-- title:
--   Cut SE: wdx step eval
-- statement:
--   The Cut SE construction uses the wdx step eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEWdExpand.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEWdExpand.lean#L24-L27

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_80.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWdExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.wdx_step_eval {m : ℕ} {f : ℂ → ℂ} {t : ℂ} (h : ℂ) (w : Fin m → ℂ) :
    (fderiv ℝ (iteratedFDeriv ℝ m f) t h) w = iteratedFDeriv ℝ (m + 1) f t (Fin.cons h w) := by sorry
