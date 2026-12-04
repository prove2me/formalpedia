-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.AB_le_Acc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:19:49.205285+00:00
-- url     : https://prove2.me/submissions/3d48f491-3d49-4cb9-9dab-4656a10f667f

import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution (k r : ℕ) : B.AB k r ≤ Acc k r := by
  unfold B.AB Acc
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (1 : ℝ) ≤ 2 * r + k + 1 := by linarith
  nlinarith [mul_nonneg hk hr, mul_nonneg (mul_nonneg hk hr) hr, mul_nonneg hk hk, mul_nonneg hr hr,
    mul_nonneg (mul_nonneg hk hk) hk, mul_nonneg (mul_nonneg hr hr) hr, mul_nonneg (mul_nonneg hk hk) hr,
    mul_nonneg (mul_nonneg hk hr) hr]
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
