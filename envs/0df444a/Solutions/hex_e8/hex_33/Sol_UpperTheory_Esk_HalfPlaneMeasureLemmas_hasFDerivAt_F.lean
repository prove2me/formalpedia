-- Prove2me | solution 1 for UpperTheory.Esk.HalfPlaneMeasureLemmas.hasFDerivAt_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:07.771936+00:00
-- url     : https://prove2.me/submissions/9e4f31bf-9c2f-4bdd-a13d-566398b2ffac

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
import Theorems.hex_ef.hex_be.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_hasDerivAt_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.HalfPlaneMeasureLemmas
theorem _root_.solution (g : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) : HasFDerivAt (F g) (D g z) z := by
  have := (hasDerivAt_F g hz).hasFDerivAt.restrictScalars ℝ
  simpa [D] using this
end UpperTheory.Esk.HalfPlaneMeasureLemmas
