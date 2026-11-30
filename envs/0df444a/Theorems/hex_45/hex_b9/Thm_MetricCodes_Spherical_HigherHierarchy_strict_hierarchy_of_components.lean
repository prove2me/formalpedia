-- Prove2me | Theorems.hex_45.hex_b9.Thm_MetricCodes_Spherical_HigherHierarchy_strict_hierarchy_of_components
-- name    : MetricCodes.Spherical.HigherHierarchy.strict_hierarchy_of_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:52.737619+00:00
-- url     : https://prove2.me/theorems/45b97372-ef0e-4996-bd68-aa0779340d33
-- title:
--   MetricCodes.Spherical.HigherHierarchy.strict_hierarchy_of_components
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
open MetricCodes.Spherical.HigherHierarchy
noncomputable section

theorem MetricCodes.Spherical.HigherHierarchy.strict_hierarchy_of_components
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlevel : ∀ r : ℕ, levelRate (r + 1) s < levelRate r s)
    (hlocalized : ∀ r : ℕ,
      localizedLevelRate (r + 1) s < localizedLevelRate r s)
    (hcode : sphericalCodeRate s ≤ localizedHierarchyRate s)
    (hrow : localizedLevelRate 1 s < localizedRowRate s)
    (hclassical : localizedRowRate s < localizedLevelRate 0 s) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s := by sorry
