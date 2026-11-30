-- Prove2me | solution 1 for UpperTheory.Esk.HalfPlaneMeasureLemmas.isOpen_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:20:40.525448+00:00
-- url     : https://prove2.me/submissions/0378cacd-c47a-45f7-a3ef-fbc4c0898826

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof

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
theorem _root_.solution : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
end UpperTheory.Esk.HalfPlaneMeasureLemmas
