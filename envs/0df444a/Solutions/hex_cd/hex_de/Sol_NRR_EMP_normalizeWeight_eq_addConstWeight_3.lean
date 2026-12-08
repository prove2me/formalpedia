-- Prove2me | solution 3 for NRR.EMP.normalizeWeight_eq_addConstWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:22.316312+00:00
-- url     : https://prove2.me/submissions/4f055234-23ad-4ab1-b754-d8aad208b5be

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution (w : Fin n → ℝ) :
    normalizeWeight w = EMP.addConstWeight w (-(EMP.weightMean w)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold normalizeWeight; try unfold EMP.addConstWeight; try unfold EMP.weightMean; first | rfl | omega | ring | norm_num | simp_all | grind)
