-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.diag_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:51:38.239778+00:00
-- url     : https://prove2.me/submissions/5baf9317-b169-4fd5-81fb-eb603d4c3031

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
import Theorems.hex_d3.hex_b5.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_diag_smul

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
theorem _root_.solution {g : GL (Fin 2) ℝ} (h01 : g 0 1 = 0) (h10 : g 1 0 = 0) (z : P) :
    (g • z).1.im = g 0 0 / g 1 1 * z.1.im := by
  rw [diag_smul h01 h10, Complex.im_ofReal_mul]
end UpperTheory.Esk.UnipotentTruncatedIntegral
