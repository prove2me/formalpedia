-- Prove2me | solution 1 for CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:59.31653+00:00
-- url     : https://prove2.me/submissions/46ec40ea-301c-4057-b568-585148f9e7f9

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Theorems.hex_96.hex_5c.Thm_HermitianMat_trace_cfc_eq
import Theorems.hex_de.hex_17.Thm_Matrix_traceNorm_Hermitian_eq_sum_abs_eigenvalues

open scoped RealInnerProductSpace
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution (A : HermitianMat n ℂ) :
    A.mat.traceNorm = A⁺.trace + A⁻.trace := by
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H,
    HermitianMat.posPart_eq_cfc_max, HermitianMat.negPart_eq_cfc_min,
    HermitianMat.trace_cfc_eq, HermitianMat.trace_cfc_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change |A.H.eigenvalues i| = max (A.H.eigenvalues i) 0 + max (-(A.H.eigenvalues i)) 0
  by_cases hi : 0 ≤ A.H.eigenvalues i
  · simp [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
  · have hi' := le_of_lt (lt_of_not_ge hi)
    simp [abs_of_nonpos hi', max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]
