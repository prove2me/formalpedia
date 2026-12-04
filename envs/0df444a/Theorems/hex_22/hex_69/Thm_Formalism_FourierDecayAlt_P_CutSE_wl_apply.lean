-- Prove2me | Theorems.hex_22.hex_69.Thm_Formalism_FourierDecayAlt_P_CutSE_wl_apply
-- name    : Formalism.FourierDecayAlt.P.CutSE.wl_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:16:54.647169+00:00
-- url     : https://prove2.me/theorems/2269cb0b-2661-57ee-8d3d-cd05258c638b
-- title:
--   Cut SE: wl apply
-- statement:
--   The Cut SE construction uses the wl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSELeib.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSELeib.lean#L15-L15

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.wl_apply (A B h : ℂ) : wl A B h = A * h + B * conj h := by sorry
