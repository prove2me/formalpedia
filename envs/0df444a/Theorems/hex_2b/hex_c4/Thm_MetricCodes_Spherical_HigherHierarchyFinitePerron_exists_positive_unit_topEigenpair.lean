-- Prove2me | Theorems.hex_2b.hex_c4.Thm_MetricCodes_Spherical_HigherHierarchyFinitePerron_exists_positive_unit_topEigenpair
-- name    : MetricCodes.Spherical.HigherHierarchyFinitePerron.exists_positive_unit_topEigenpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:56.928481+00:00
-- url     : https://prove2.me/theorems/2bc40e63-0792-4146-af76-eaf22db1fa33
-- title:
--   MetricCodes.Spherical.HigherHierarchyFinitePerron.exists_positive_unit_topEigenpair
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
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

theorem MetricCodes.Spherical.HigherHierarchyFinitePerron.exists_positive_unit_topEigenpair (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : I → ℝ,
      (∀ i : I, 0 < x i) ∧
      (∑ i : I, x i ^ 2) = 1 ∧
      (∀ i : I, ∑ j : I, A i j * x j = topEigenvalue A * x i) := by sorry
