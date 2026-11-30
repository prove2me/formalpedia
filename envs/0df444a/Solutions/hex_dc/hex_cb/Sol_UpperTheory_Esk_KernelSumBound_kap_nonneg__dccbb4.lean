-- Prove2me | solution 1 for UpperTheory.Esk.KernelSumBound.kap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:18:36.025679+00:00
-- url     : https://prove2.me/submissions/368ceed9-1cd0-4da2-9384-ae36a75f544f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_04.hex_4c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSumBoundedProof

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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelSumBound
namespace UpperTheory.Esk.KernelSumBound
theorem _root_.solution (z w : P) : 0 ≤ kap z w := by
  unfold kap
  split_ifs with h
  · exact div_nonneg (mul_nonneg (by norm_num) h.le) (by positivity)
  · exact le_rfl
end UpperTheory.Esk.KernelSumBound
