-- Prove2me | Theorems.hex_3d.hex_b0.Thm_MetricCodes_Spherical_HigherYoungAllRankGTCharacteristicResidue_FiniteInterlacing_gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
-- name    : MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue.FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:03.313092+00:00
-- url     : https://prove2.me/theorems/3db046a1-af1c-417a-a7c1-829e5137442d
-- title:
--   MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue.FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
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
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MetricCodes
open MetricCodes.Spherical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
open scoped BigOperators
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherChannel

theorem MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue.FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (weight : Fin (r + 1) × Bool → ℝ) (scale : ℝ)
    (hresolvent : ∀ z : ℝ,
      (∀ i : Fin (r + 1) × Bool,
        z ≠ signedNode (ambientShift n lam) i) →
      scale * (channelNumeratorPolynomial (wallShift n r)
          (stabilizerShift n mu)).eval z /
          (gtChannelCharacteristicPolynomial n lam).eval z =
        ∑ i : Fin (r + 1) × Bool,
          weight i / (z - signedNode (ambientShift n lam) i))
    (row : Fin (r + 1)) :
    weight (row, true) = scale * plusProbability n lam mu row := by sorry
