-- Prove2me | Theorems.hex_3a.hex_65.Thm_HamSimLCU_corollary_7
-- name    : HamSimLCU.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:52.932628+00:00
-- url     : https://prove2.me/theorems/3a651b63-d6bf-511d-8cbb-409985f02423
-- title:
--   Corollary 7 — $\gamma\ge1+\log(\eta)/2+\frac1{2k}\log((2k)^{5/2}/\delta)$ gives $P_-\le\delta$ and $k^2e^{-2\gamma(k+1)}\le1/2$
-- statement:
--   Let $0<\delta\le1$, $k>0$ and $\gamma\ge1+\log(\eta)/2+\frac1{2k}\log\big((2k)^{5/2}/\delta\big)$. For the coefficients (17):
--
--   * $4\kappa/(\kappa+1)^2\le\delta$, so Theorem 3's protocol for any unitaries (in particular $S_\chi(\lambda/\ell_q)^{\ell_q}$) has $P_-\le\delta$ on every unit input;
--   * $k^2e^{-2\gamma(k+1)}\le1/2$.
--
--   Differences from the source:
--   - generalization: γ with e^{γ(k+1)} an integer (Definition 1) → every real γ above the threshold; reason: the proof does not use integrality; the integer case is a special case
--   - encoding: δ ≤ 1 → 0 < δ ≤ 1; reason: log((2k)^{5/2}/δ) is undefined for δ ≤ 0
--   - reading: P₋ ≤ δ → 4κ/(κ+1)² ≤ δ, and subFailProb of lcuProtocol (coeff17 k γ) U ≤ δ for all unitaries U_q and unit inputs; reason: P₋ is Theorem 3's subtraction-failure probability, bounded by (6)
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Corollary 7, p. 8

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

/-!
# Corollary 7 (arXiv:1202.5822v1, p. 8)

For the coefficients of Definition 1, `0 < δ ≤ 1`, `k > 0` and
`γ ≥ 1 + log(η)/2 + (1/(2k)) log((2k)^{5/2}/δ)`: the subtraction-failure bound of Theorem 3 is at
most `δ` (`4κ/(κ+1)² ≤ δ`, so Theorem 3's protocol for any unitaries `U_q`, in particular
`S_χ(λ/ℓ_q)^{ℓ_q}`, has `P₋ ≤ δ` on every unit input), and `k² e^{−2γ(k+1)} ≤ 1/2`.
-/

namespace HamSimLCU

open Matrix

theorem corollary_7 (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ)
    (hγ : 1 + Real.log eta / 2 + Real.log ((2 * (k : ℝ)) ^ ((5 : ℝ) / 2) / δ) / (2 * k) ≤ γ) :
    4 * kappa (coeff17 k γ) / (kappa (coeff17 k γ) + 1) ^ 2 ≤ δ ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Fin (k + 1) → Matrix ι ι ℂ),
      (∀ q, U q ∈ Matrix.unitaryGroup ι ℂ) → ∀ ψ : ι → ℂ, SparseHamSim.IsUnitVec ψ →
        subFailProb (lcuProtocol (coeff17 k γ) U) ψ ≤ δ) ∧
    (k : ℝ) ^ 2 * Real.exp (-2 * γ * ((k : ℝ) + 1)) ≤ 1 / 2 := by sorry

end HamSimLCU
