-- Prove2me | solution 1 for Matrix.PosSemidef.traceNorm_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:39.781908+00:00
-- url     : https://prove2.me/submissions/c5a0d844-f961-4379-906c-6a1098df4b99

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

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
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (RCLike.ofReal (K := ℂ) A.traceNorm) = A.trace := by
  unfold traceNorm
  have hA2 : 0 ≤ A * A := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa [hA.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have hsq : CFC.sqrt (Aᴴ * A) = A := by
    rw [hA.isHermitian.eq]
    exact (CFC.sqrt_eq_iff _ _ hA2 hA.nonneg).mpr rfl
  rw [hsq]
  have him : 0 = A.trace.im := (Complex.nonneg_iff.mp hA.trace_nonneg).2
  exact Complex.ext rfl (by simp [← him])
