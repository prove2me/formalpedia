-- Prove2me | Theorems.hex_1c.hex_31.Thm_PosSemidefEntry_apply_eq_zero_of_diag_re_eq_zero
-- name    : PosSemidefEntry.apply_eq_zero_of_diag_re_eq_zero
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:30.180734+00:00
-- url     : https://prove2.me/theorems/1c318f09-9db5-56f1-b690-1b113b377a0d
-- title:
--   A positive semidefinite matrix with a vanishing diagonal entry has a vanishing row
-- statement:
--   **A positive semidefinite matrix with a vanishing diagonal entry has a vanishing row.** If
--   $M \succeq 0$ and $\operatorname{Re}(M_{ii}) = 0$, then $M_{ij} = 0$ for every $j$.
--
--   A state that assigns probability zero to a basis vector has no coherence with it at all. This is the
--   statement that lets a "supported on a set $S$" hypothesis — phrased, as it naturally is, only on the
--   diagonal — be used to discard every term of a double sum that leaves $S$.
--
--   **Formalization Note** Immediate from the entrywise Cauchy–Schwarz bound
--   $|M_{ij}|^2 \le \operatorname{Re}(M_{ii})\operatorname{Re}(M_{jj})$. Stated for an arbitrary index
--   type.
-- source:
--   Derived statement, proved here. The entrywise Cauchy-Schwarz bound for positive semidefinite matrices, which Mathlib does not have; it is the step that Gottesman-Chuang, 'Quantum Digital Signatures' (arXiv:quant-ph/0105032v2), Appendix A asserts without derivation.

import Mathlib

open scoped Matrix ComplexOrder

namespace PosSemidefEntry

theorem apply_eq_zero_of_diag_re_eq_zero {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {i : ι} (hi : (M i i).re = 0) (j : ι) : M i j = 0 := by sorry

end PosSemidefEntry
