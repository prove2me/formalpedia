-- Prove2me | Theorems.hex_25.hex_75.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_mfs_dZ
-- name    : Formalism.FourierDecayAlt.P.CutSE.JSW.mfs_dZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:05:29.66958+00:00
-- url     : https://prove2.me/theorems/257514f6-d121-5bc9-930d-7df481be72fa
-- title:
--   JSW: mfs d Z
-- statement:
--   The JSW construction uses the mfs d Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L69-L71

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.JSW.mfs_dZ {m : ℂ → ℂ} {t : ℂ} (s : ℂ) (hm : DifferentiableAt ℝ m t) :
    NF.dZ (fun w => m w * fsv s w) t = (NF.dZ m t + s * m t) * fsv s t := by sorry
