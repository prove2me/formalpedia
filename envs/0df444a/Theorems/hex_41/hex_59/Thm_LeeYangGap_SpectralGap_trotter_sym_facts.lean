-- Prove2me | Theorems.hex_41.hex_59.Thm_LeeYangGap_SpectralGap_trotter_sym_facts
-- name    : LeeYangGap.SpectralGap.trotter_sym_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:45.981005+00:00
-- url     : https://prove2.me/theorems/41593621-ced9-4e8f-ada7-ddbc3306f04a
-- title:
--   One-step bounds for the symmetrized Trotter step
-- statement:
--   Let $H$ be a Lee–Yang Hamiltonian, $h\ge0$, $\Gamma=3W+nh$ and $\epsilon>0$ with $\epsilon\Gamma\le\frac12$. Let $F=\sum_iZ_i$, $L=\prod_{ij}e^{-\frac\epsilon2H_{ij}}$ and
--   $$R=e^{\epsilon hF/2}\,L^\dagger L\,e^{\epsilon hF/2},\qquad T=e^{-\epsilon H_h}.$$
--   Then $R$ is Hermitian, $R\succeq e^{-\epsilon\Gamma}I$, $T\succeq e^{-\epsilon\Gamma}I$, and
--   $$\|R-T\|\le2\epsilon^2\Gamma^2.$$
--
--   $R$ is similar to the Trotter step $S_\epsilon=Le^{\epsilon hF}L^\dagger$ (it is the operator of Eq. (82)); the bounds are those of Lemma 13 and Eq. (87) for this product of exponentials.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Appendix A, Lemma 13 (Eqs. (61)-(64)) and Eqs. (82), (87)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem trotter_sym_facts {n : ℕ} (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 ≤ h)
    (ε : ℝ) (hε : 0 < ε) (hεΓ : ε * gamma B h ≤ 1 / 2) :
    (trotterSym B h ε).IsHermitian ∧
    (trotterSym B h ε - (Real.exp (-(ε * gamma B h)) : ℂ) • 1).PosSemidef ∧
    (mexp ((-ε : ℂ) • fieldHamiltonian B h) - (Real.exp (-(ε * gamma B h)) : ℂ) • 1).PosSemidef ∧
    ‖trotterSym B h ε - mexp ((-ε : ℂ) • fieldHamiltonian B h)‖ ≤ 2 * ε ^ 2 * (gamma B h) ^ 2 := by sorry
end LeeYangGap.SpectralGap
