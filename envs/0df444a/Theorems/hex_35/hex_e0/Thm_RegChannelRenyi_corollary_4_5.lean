-- Prove2me | Theorems.hex_35.hex_e0.Thm_RegChannelRenyi_corollary_4_5
-- name    : RegChannelRenyi.corollary_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:03.034642+00:00
-- url     : https://prove2.me/theorems/35e01600-dd93-588e-ac5f-e3c6713ace77
-- title:
--   Corollary 4.5: generalized quantum Stein lemma for arbitrary state sequences under the strong converse (158)
-- statement:
--   Let $S_n\subseteq S(H^{\otimes n})$, $n\ge1$, be nonempty, closed and convex sets with $S_n\otimes S_m\subseteq S_{n+m}$, and let $S_1$ contain a state $\tau>0$. Let $(\rho_n)_{n\ge1}$ be states for which the limit $R=\lim_n\frac1nD(\rho_n\|S_n)$ exists (157), $D(\rho_n\|S_n)=\min_{\sigma_n\in S_n}D(\rho_n\|\sigma_n)$, and assume the strong converse (158): for every $\eta>0$ and every sequence of tests $0\le T_n\le1$, $\sup_{\sigma_n\in S_n}\operatorname{tr}[\sigma_nT_n]\le e^{-n(R+\eta)}$ for all $n\ge1$ implies $\lim_n\operatorname{tr}[\rho_nT_n]=0$. Then for every $\varepsilon\in(0,1)$, $\lim_{n\to\infty}-\frac1n\log\beta^\varepsilon_n(\rho_n\|S_n)=R$ (159), with $\beta^\varepsilon_n$ as in (156).
--
--   Differences from the source:
--   - encoding: the limit R of (157) → R : ℝ; reason: 0 ≤ D(ρ_n‖S_n) ≤ D(ρ_n‖τ^{⊗n}) ≤ −n log λ_min(τ) (τ^{⊗n} ∈ S_n), so the limit is finite
--   - encoding: D(ρ_n‖S_n) = min_{σ_n ∈ S_n} D(ρ_n‖σ_n) → infimum over S_n; reason: S_n is compact and D(ρ‖·) lower semicontinuous, so the infimum is the minimum; attainment is not part of the claim
--   - reading: (158): 'sup_{σ_n ∈ S_n} tr[σ_n T_n] ≤ e^{−n(R+η)}' for a sequence of tests → the bound for every n ≥ 1; reason: the premise is a condition on the whole sequence
--   - encoding: H^{⊗n} and S_n ⊗ S_m ⊆ S_{n+m} → index type Fin n → ι; σ ⊗ σ′ placed on the first n and last m factors of Fin (n+m) → ι; reason: canonical identification H^{⊗n} ⊗ H^{⊗m} ≅ H^{⊗(n+m)}
--   - encoding: −(1/n) log β and the type-II errors → β and the worst-case error in [0, ∞], the rate in EReal with −log 0 = +∞; reason: Lean convention; same values
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Corollary 4.5, p. 17

import Mathlib
import Definitions.hex_23.hex_4c.Def_RegChannelRenyi_Applications
import Definitions.hex_45.hex_1a.Def_RegChannelRenyi_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Corollary 4.5 (arXiv:2609.29885v1, p. 17). Let `S_n ⊆ S(H^{⊗n})` be nonempty, closed and
convex with `S_n ⊗ S_m ⊆ S_{n+m}`, and `S_1` containing a state `τ > 0`; let `(ρ_n)_{n≥1}` be states
for which `R = lim (1/n) D(ρ_n‖S_n)` exists (157) and the strong converse (158) holds: for every
`η > 0` and tests `0 ≤ T_n ≤ 1`, `sup_{σ_n ∈ S_n} tr[σ_n T_n] ≤ e^{−n(R+η)}` implies
`lim tr[ρ_n T_n] = 0`. Then for every `ε ∈ (0,1)`, `lim −(1/n) log β^ε_n(ρ_n‖S_n) = R` (159). -/
theorem corollary_4_5 {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : (n : ℕ) → Set (Matrix (Fin n → ι) (Fin n → ι) ℂ))
    (hS_sub : ∀ n, 1 ≤ n → ∀ σ ∈ S n, IsDensity σ)
    (hS_ne : ∀ n, 1 ≤ n → (S n).Nonempty)
    (hS_closed : ∀ n, 1 ≤ n → IsClosed (S n))
    (hS_convex : ∀ n, 1 ≤ n → Convex ℝ (S n))
    (hS_tensor : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ σ ∈ S n, ∀ σ' ∈ S m, kronCat σ σ' ∈ S (n + m))
    (τ : Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ) (hτ : τ ∈ S 1) (hτpos : τ.PosDef)
    (ρ : (n : ℕ) → Matrix (Fin n → ι) (Fin n → ι) ℂ) (hρ : ∀ n, 1 ≤ n → IsDensity (ρ n))
    (Rlim : ℝ)
    (hR : Tendsto (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * setRelEnt (ρ n) (S n)) atTop
      (𝓝 (Rlim : EReal)))
    (hconv : ∀ η : ℝ, 0 < η → ∀ T : (n : ℕ) → Matrix (Fin n → ι) (Fin n → ι) ℂ,
      (∀ n, 1 ≤ n → (T n).PosSemidef ∧ (1 - T n).PosSemidef) →
      (∀ n, 1 ≤ n → worstTypeII (S n) (T n) ≤ ENNReal.ofReal (Real.exp (-(n * (Rlim + η))))) →
      Tendsto (fun n : ℕ => (ρ n * T n).trace.re) atTop (𝓝 0))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => rate n (steinBeta ε (ρ n) (S n))) atTop (𝓝 (Rlim : EReal)) := by sorry

end RegChannelRenyi
