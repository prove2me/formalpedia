-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.cont_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:55.444918+00:00
-- url     : https://prove2.me/submissions/baaa4752-a419-430e-9357-3dc86c62f6a9

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution (A s : ℝ) : Continuous (D A s) := by
  unfold D
  exact (continuous_const.mul Complex.continuous_ofReal).add continuous_const
end UpperTheory.Esk.DiagonalIntegrandLemmas
