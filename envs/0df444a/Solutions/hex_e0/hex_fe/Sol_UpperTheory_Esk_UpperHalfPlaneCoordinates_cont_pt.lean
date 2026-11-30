-- Prove2me | solution 1 for UpperTheory.Esk.UpperHalfPlaneCoordinates.cont_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:46.132742+00:00
-- url     : https://prove2.me/submissions/2e53c0b5-f0f4-4a61-b792-fd7213951e87

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof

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
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem _root_.solution : Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2) := by
  unfold pt
  exact Continuous.subtype_mk (by fun_prop) _
end UpperTheory.Esk.UpperHalfPlaneCoordinates
