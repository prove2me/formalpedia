-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.lower_right_ne_zero_of_upper_right_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:24:01.949881+00:00
-- url     : https://prove2.me/submissions/032dded5-e785-425e-ad7d-e3dceefa26cf

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk
namespace UpperTheory.Esk.UnipotentTruncatedIntegral
theorem _root_.solution {g : GL (Fin 2) ℝ} (h01 : g 0 1 = 0) : g 1 1 ≠ 0 := by
  intro h; apply g.det_ne_zero; rw [det_eq, h, h01]; ring
end UpperTheory.Esk.UnipotentTruncatedIntegral
