-- Prove2me | solution 1 for Formalism.L2.Th1.F.Hk1.integrable_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:33:10.952917+00:00
-- url     : https://prove2.me/submissions/cb270611-0e9a-4e71-a714-e4387be3d718

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_3d.hex_46.Thm_Formalism_L2_Th1_F_Hk1_integrable_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Hk1
namespace Formalism.L2.Th1.F.Hk1
theorem _root_.solution (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun t : ℝ => t * (1 + t ^ 2) ^ (-(2 + s))) := by
  refine (integrable_J (1 + s) (by linarith)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  have hu : 0 < 1 + t ^ 2 := by positivity
  have h1 : (1 + t ^ 2) ^ (-(1 + s)) = (1 + t ^ 2) * (1 + t ^ 2) ^ (-(2 + s)) := by
    rw [show -(1 + s) = (1 : ℝ) + -(2 + s) by ring, Real.rpow_add hu, Real.rpow_one]
  rw [h1, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
end Formalism.L2.Th1.F.Hk1
