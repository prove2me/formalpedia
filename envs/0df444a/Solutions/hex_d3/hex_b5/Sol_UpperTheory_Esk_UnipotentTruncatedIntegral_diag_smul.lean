-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.diag_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:36:59.089126+00:00
-- url     : https://prove2.me/submissions/93c7e3ef-4580-48c7-b085-15126eafb1ac

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
import Theorems.hex_f0.hex_a1.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_lower_right_ne_zero_of_upper_right_zero
import Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul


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
    (g • z).1 = ((g 0 0 / g 1 1 : ℝ) : ℂ) * z.1 := by
  have h11 := lower_right_ne_zero_of_upper_right_zero h01
  rw [coe_smul]; simp only [num, den, h01, h10]; push_cast
  field_simp
  ring
end UpperTheory.Esk.UnipotentTruncatedIntegral
