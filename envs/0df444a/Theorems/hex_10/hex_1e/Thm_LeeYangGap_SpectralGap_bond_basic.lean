-- Prove2me | Theorems.hex_10.hex_1e.Thm_LeeYangGap_SpectralGap_bond_basic
-- name    : LeeYangGap.SpectralGap.bond_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:48.617445+00:00
-- url     : https://prove2.me/theorems/101ef945-d1b1-4b6d-892b-52605dd5fa3a
-- title:
--   Bond terms are Hermitian with $\|H_{ij}\|\le3w^z_{ij}$
-- statement:
--   For a bond $ij$ with real coefficients, the bond Hamiltonian
--   $$H_{ij}=-w^z_{ij}Z_iZ_j+w^x_{ij}X_iX_j+w^y_{ij}Y_iY_j+w^{xy}_{ij}X_iY_j+w^{yx}_{ij}Y_iX_j$$
--   is Hermitian. If moreover the Lee–Yang condition (Eq. (2) of the source) holds on this bond, then $w^z_{ij}\ge0$ and the operator norm satisfies
--   $$\|H_{ij}\|\le3\,w^z_{ij}.$$
--
--   This is the norm bound used after Eq. (7) of the source to obtain $\|H_h\|\le\Gamma$ and the Trotter estimates of Appendix A.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Section 2, text after Eq. (7) (bound ||H_ij|| <= 3 w^z_ij)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem bond_basic {n : ℕ} (b : Bond n) :
    (bondHamiltonian b).IsHermitian ∧
    (b.Admissible → 0 ≤ b.wz ∧ ‖bondHamiltonian b‖ ≤ 3 * b.wz) := by sorry
end LeeYangGap.SpectralGap
