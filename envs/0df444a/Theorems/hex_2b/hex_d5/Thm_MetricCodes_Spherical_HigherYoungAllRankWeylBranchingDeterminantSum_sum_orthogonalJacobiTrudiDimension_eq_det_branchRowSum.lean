-- Prove2me | Theorems.hex_2b.hex_d5.Thm_MetricCodes_Spherical_HigherYoungAllRankWeylBranchingDeterminantSum_sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
-- name    : MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum.sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:01.713242+00:00
-- url     : https://prove2.me/theorems/2bd596bf-f8bf-416c-9442-35a2eea3f3e6
-- title:
--   MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum.sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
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
open scoped BigOperators
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingRowDifference

theorem MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum.sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (∑ mu : FullBranchWeight lam,
      orthogonalJacobiTrudiDimension n (fullBranchSignature mu)) =
      Matrix.det (fun i j =>
        ∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
          branchJacobiTrudiRow n lam i x j) := by sorry
