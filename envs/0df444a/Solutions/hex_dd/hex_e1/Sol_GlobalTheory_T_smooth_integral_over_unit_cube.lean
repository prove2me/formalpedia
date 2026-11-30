-- Prove2me | solution 1 for GlobalTheory.T.smooth_integral_over_unit_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:04.871987+00:00
-- url     : https://prove2.me/submissions/bed04f46-4f7e-4740-9428-708e770fd865

import Mathlib
import Definitions.hex_53.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothIntegralOverUnitCube
import Mathlib
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothIntegralOverUnitCubeStatement
import Theorems.hex_a6.hex_79.Thm_GlobalTheory_contDiffOn_setIntegral_Icc_of_contDiffOn_param


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (O : Set E) (F : E × (ι → ℝ) → ℂ), IsOpen O → ContDiffOn ℝ ∞ F (O ×ˢ Set.univ) → ContDiffOn ℝ ∞ (fun v => ∫ x in Icc (0 : ι → ℝ) 1, F (v, x)) O := by
  first | exact @GlobalTheory.contDiffOn_setIntegral_Icc_of_contDiffOn_param | exact GlobalTheory.contDiffOn_setIntegral_Icc_of_contDiffOn_param | (intros; apply GlobalTheory.contDiffOn_setIntegral_Icc_of_contDiffOn_param <;> assumption)
end _root_.GlobalTheory.T
