-- Prove2me | Theorems.hex_1b.hex_60.Thm_LeeYangGap_SpectralGap_bond_exp_LY
-- name    : LeeYangGap.SpectralGap.bond_exp_LY
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:42.717878+00:00
-- url     : https://prove2.me/theorems/1b60e1af-81c6-48c4-b4bf-b2a38d5b9f72
-- title:
--   Perturbed bond exponentials are Lee–Yang operators
-- statement:
--   Let $ij$ be a bond satisfying the Lee–Yang condition (Eq. (2) of the source), $\tau\ge0$ and $\delta>0$. Let $P_{ij}$ be the diagonal projector onto configurations with $x_i=x_j$. Then the $n$-qubit operator
--   $$e^{-\tau H_{ij}}+\delta\,P_{ij}$$
--   is Lee–Yang: its generating polynomial $\sum_{x,x'}K_{xx'}z^xw^{x'}$ has no zero when all $|z_l|,|w_l|<1$.
--
--   The two-qubit factor satisfies the Suzuki–Fisher criterion with strict inequality exactly because $2w^z_{ij}\ge|w^x-w^y+i(\cdots)|+|w^x+w^y+i(\cdots)|$; the small perturbation makes the inequality strict, and the limit $\delta\to0$ is taken later by Hurwitz's theorem. This is the local input to Lemma 2.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (bond-level Lee-Yang property behind the cited Suzuki-Fisher theorem [48])

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem bond_exp_LY {n : ℕ} (b : Bond n) (hb : b.Admissible) (τ δ : ℝ) (hτ : 0 ≤ τ)
    (hδ : 0 < δ) :
    IsLY (mexp ((-τ : ℂ) • bondHamiltonian b) + (δ : ℂ) • bondParityProj b) := by sorry
end LeeYangGap.SpectralGap
