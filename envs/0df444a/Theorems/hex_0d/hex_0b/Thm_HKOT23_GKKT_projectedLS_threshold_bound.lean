-- Prove2me | Theorems.hex_0d.hex_0b.Thm_HKOT23_GKKT_projectedLS_threshold_bound
-- name    : HKOT23.GKKT.projectedLS_threshold_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:35:16.269151+00:00
-- url     : https://prove2.me/theorems/0d0b6488-2bcb-5977-93b4-b299bba0ef70
-- title:
--   The projected least-squares threshold is at most the operator error
-- statement:
--   Let $L,\rho\in M_d(\mathbb C)$, with $L$ Hermitian and $\rho$ positive semidefinite of trace one. Let $\lambda_i(L)$ be the Hermitian eigenvalues of $L$. Suppose real numbers $x,\eta$ satisfy $x\ge0$,
--   $$\sum_i\max(0,\lambda_i(L)-x)=1,\qquad\|L-\rho\|_{\mathrm{op}}\le\eta.$$
--   Then
--   $$0\le x\le\eta.$$
--
--   This controls the spectral shift introduced by projected least-squares postprocessing using the preliminary estimator's operator error.
-- source:
--   Local proved source: [Solutions/HKOT23ProjectedLS.lean, lines 71–101](/home/krivi/internship/lean/Solutions/HKOT23ProjectedLS.lean:71) (source module Solutions.HKOT23ProjectedLS). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
import Theorems.hex_8b.hex_53.Thm_HKOT23_GKKT_pls_threshold_le_error
set_option autoImplicit false
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.projectedLS_threshold_bound {d : ℕ} (L ρ : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ=1)
    (x η : ℝ) (hx : 0 ≤ x)
    (hroot : ∑ i, max 0 (hL.eigenvalues i-x)=1) (herror : ‖L-ρ‖ ≤ η) :
    x ∈ Set.Icc 0 η := by sorry
