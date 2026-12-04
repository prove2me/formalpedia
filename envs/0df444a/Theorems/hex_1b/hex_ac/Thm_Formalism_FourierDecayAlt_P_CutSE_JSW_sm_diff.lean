-- Prove2me | Theorems.hex_1b.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_sm_diff
-- name    : Formalism.FourierDecayAlt.P.CutSE.JSW.sm_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:21:12.53098+00:00
-- url     : https://prove2.me/theorems/1baca4e4-ceae-5921-912f-491bd771e61a
-- title:
--   JSW: sm diff
-- statement:
--   The JSW construction uses the sm diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L77-L78

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Theorems.hex_c5.hex_26.Thm_PI_UnitaryCorollaryDerivatives_CCA_sm_diff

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

theorem Formalism.FourierDecayAlt.P.CutSE.JSW.sm_diff {m : ℂ → ℂ} (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {t : ℂ} (ht : t ≠ 0) : DifferentiableAt ℝ m t := by sorry
