-- Prove2me | solution 1 for HermitianMat.inner_mono
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:12.25338+00:00
-- url     : https://prove2.me/submissions/59f6b174-5892-457e-9b0d-0962679aa2ef

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Theorems.hex_bc.hex_da.Thm_HermitianMat_inner_ge_zero

noncomputable section

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix hiding le_iff
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
open HermitianMat
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution {A B C : HermitianMat n ℂ} (hA : 0 ≤ A) (hBC : B ≤ C) :
    ⟪A, B⟫ ≤ ⟪A, C⟫ := by
  have hsub : 0 ≤ C - B := by
    rw [zero_le_iff, mat_sub, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
    exact le_iff.mp hBC
  have h := inner_ge_zero hA hsub
  rw [inner_sub_right] at h
  linarith
