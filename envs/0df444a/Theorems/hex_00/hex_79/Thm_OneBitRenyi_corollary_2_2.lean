-- Prove2me | Theorems.hex_00.hex_79.Thm_OneBitRenyi_corollary_2_2
-- name    : OneBitRenyi.corollary_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:22.97891+00:00
-- url     : https://prove2.me/theorems/007901f3-d3fc-57db-b59c-413734103876
-- title:
--   Corollary 2.2 — an all-order gap $\gamma_{320}>1.4\times10^{-3}$ at output dimension 320
-- statement:
--   For $r=2$, $d=80$, $K=320$,
--
--   $$
--   \gamma_{320}=\log\frac{320^4}{76481\,(370+1/100)^2}>1.4\times10^{-3}\quad(11),
--   $$
--
--   and the Haar-orthogonal model satisfies $\Pr[\inf_{p\in[0,\infty]}\Delta^\Omega_p(\Phi_N)\ge\gamma_{320}]\to1$ as $N\to\infty$ (12).
--
--   Differences from the source:
--   - encoding: $\Pr[\cdot]$ in the Haar-orthogonal model → the outer measure of the event under `haarModel r d N` (product of normalized Haar measures on `O(N)`); reason: no measurability side condition; equals the probability for the measurable events of the paper
--   - encoding: $c\le\inf_{p\in[0,\infty]}\Delta^\Omega_p$ → `∀ p : ℝ≥0∞, c ≤ bellGap p Φ`; reason: equivalent; no infimum default can carry the bound
--   - encoding: $1.4\times10^{-3}$ → `7 / 5000`; reason: the same number
--   - encoding: $\pi_N$ of (5) as a representation of $G_{r,d}$ → `piN ω g` with entries $\prod_j\rho_j(g_j)_{x_j,y_j}$ on $(\mathbb R^N)^{\otimes r}$ indexed by `Fin r → Fin N`; reason: the homomorphic extension of (5); only the branch matrices enter $\Phi_N$
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Corollary 2.2, p. 5

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_bb.hex_13.Def_OneBitRenyi_Haar

open Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Corollary 2.2** (an all-order gap at output dimension 320), arXiv:2609.18747v1, p. 5. For
`r = 2`, `d = 80`, `K = 320`, `γ_320 = log (320⁴ / (76481 (370 + 1/100)²)) > 1.4 × 10⁻³` (11), and the
Haar-orthogonal model satisfies `Pr[inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_N) ≥ γ_320] → 1` (12). -/
theorem corollary_2_2 :
    (7 / 5000 : ℝ) < gamma320 ∧
    Tendsto (fun N => haarModel 2 80 N
      {ω | ∀ p : ℝ≥0∞, gamma320 ≤ bellGap p (chanRep (S 2 80) (piN ω))}) atTop (𝓝 1) := by sorry

end OneBitRenyi
