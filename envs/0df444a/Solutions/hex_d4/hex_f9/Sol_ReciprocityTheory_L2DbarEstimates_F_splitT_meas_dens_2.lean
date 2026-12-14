-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.splitT_meas_dens
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:35.219516+00:00
-- url     : https://prove2.me/submissions/8858bada-fbc6-4cc8-a192-c2365ea5c7b2

import Mathlib
import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_33.hex_cc.Def_ReciprocityTheory_L2DbarEstimates_Localization_SplitTest
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {z : M → V n}
theorem solution (ph : M → ℝ) (hph : Continuous ph) :
    Measurable (fun x => ENNReal.ofReal (Real.exp (-ph x))) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
