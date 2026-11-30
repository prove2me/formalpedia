-- Prove2me | solution 1 for MetricCodes.Spherical.HigherHierarchyFinitePerron.rayleigh_le_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:41.72687+00:00
-- url     : https://prove2.me/submissions/85d471bf-7586-44b2-ac58-0ffb058f4776

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_10.hex_67.Thm_MetricCodes_Spherical_HigherHierarchyFinitePerron_rayleigh_bddAbove

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
set_option autoImplicit false
open Metric
open scoped BigOperators InnerProductSpace Matrix
open MetricCodes.Spherical.HigherHierarchyFinitePerron
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
namespace MetricCodes.Spherical.HigherHierarchyFinitePerron
theorem _root_.solution (A : Matrix I I ℝ)
    (x : Space I) (hx : x ≠ 0) :
    rayleigh A x ≤ topEigenvalue A := by
  exact le_ciSup (rayleigh_bddAbove A) ⟨x, hx⟩
end MetricCodes.Spherical.HigherHierarchyFinitePerron
