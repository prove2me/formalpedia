-- Prove2me | solution 1 for UpperTheory.Esk.InverseSeriesLemmas.enorm_smul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:32:40.023358+00:00
-- url     : https://prove2.me/submissions/3d872a90-6bfd-42b4-97b8-848f3865a504

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_f4.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_InverseSeriesSummable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.InverseSeriesLemmas
namespace UpperTheory.Esk.InverseSeriesLemmas
theorem _root_.solution (r : ℝ) (hr : 0 ≤ r) (x : ℂ) : ‖r • x‖ₑ = ENNReal.ofReal r * ‖x‖ₑ := by
  rw [enorm_smul, Real.enorm_eq_ofReal hr]
end UpperTheory.Esk.InverseSeriesLemmas
