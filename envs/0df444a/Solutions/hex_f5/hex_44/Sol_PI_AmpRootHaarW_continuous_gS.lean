-- Prove2me | solution 1 for PI.AmpRootHaarW.continuous_gS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:24:48.304806+00:00
-- url     : https://prove2.me/submissions/c856a64e-6dbb-48e7-9049-a2dced15f1ed

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
import Theorems.hex_39.hex_2a.Thm_PI_AmpRootJacW_continuous_vM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution (p : Point ℂ (r + 1)) (s' : rootPat p → ℂ) (q : rootPat p) : Continuous (gS p s' q) := by
  unfold gS
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_vM _)).matrix_elem _ _)
end PI.AmpRootHaarW
