-- Prove2me | Theorems.hex_2f.hex_a6.Thm_TeleMetrology_eq_40_85
-- name    : TeleMetrology.eq_40_85
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:00.898772+00:00
-- url     : https://prove2.me/theorems/2fa6d4e8-88e1-50b2-a860-7613dbcf75b1
-- title:
--   Eqs. (39), (40) and (85): programmable channels, $\bar I^n_\theta\le nB(\sigma_{\mathcal E_\theta})$ and $p_{err}\ge[1-D(\sigma_0^{\otimes n},\sigma_1^{\otimes n})]/2$
-- statement:
--   Let $\mathcal U:\mathbb C^d\otimes\mathbb C^\pi\to\mathbb C^{d'}$ be a CPTP map (the processor, common to all channels) and write $\mathcal E_\sigma(\rho)=\mathcal U(\rho\otimes\sigma)$ for a programme state $\sigma$ on $\mathbb C^\pi$.
--   (a) For programme states $(\sigma_\theta)_{\theta\in\Theta}$, every $n$ and every valid adaptive protocol with $n$ probings of $\mathcal E_{\sigma_\theta}$, $F[\rho^n_{ab}(\theta),\rho^n_{ab}(\theta')]\ge F(\sigma_\theta,\sigma_{\theta'})^n$ for $\theta,\theta'\in\Theta$ (Eq. (39)), and for every $\theta\in\Theta$
--   $$\bar I^n_\theta\le n\,\limsup_{\theta'\to\theta}\frac{8[1-F(\sigma_\theta,\sigma_{\theta'})]}{(\theta'-\theta)^2}\quad\text{(Eq. (40))}.$$
--   (b) For programme states $\sigma_0,\sigma_1$, every $n$ and every valid protocol, $p(k'\ne k|P)\ge[1-D(\sigma_0^{\otimes n},\sigma_1^{\otimes n})]/2$ (Eq. (85)); hence (for $d\ge1$) $p_{err}\ge[1-D(\sigma_0^{\otimes n},\sigma_1^{\otimes n})]/2$.
--
--   Differences from the source:
--   - reading: programmable channel E(ρ) = U(ρ ⊗ σ_E) with 'a weak θ-dependence in U' allowed (footnote [57]) → one CPTP processor U for every parameter value (resp. for both channels), finite dimension; reason: Eq. (19) requires a 'trace-preserving and θ-independent QO Λ̃' (PDF 7) and footnote [61] speaks of the finite-dimensional proofs; footnote [57]'s O(dθ²) dependence is a remark, not part of the bounds
--   - reading: 8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ² with infinitesimal dθ (Eqs. (1), (7)) → limsup of 8(1 − F(ρ_θ, ρ_θ'))/(θ' − θ)² as θ' → θ inside Θ \ {θ}, valued in [0, ∞] (qfiOf); reason: the paper's expression whenever the limit exists; the limsup needs no differentiability and makes the identities exact
--   - encoding: adaptive protocol P = {Λ_0, …, Λ_n} with dynamic registers a, b (Fig. 1, Eq. (25)); outputs averaged over measurement outcomes → Protocol d d' n: arbitrary finite register types per round, initial state ρ0 of register plus first probe, CPTP maps Λ i, final CPTP map Λfin to an arbitrary finite output; Λ_n = Λfin ∘ Λ (n−1); reason: Lean convention; every protocol of the paper is one of these and conversely
--   - encoding: qudit dimension d (implicitly ≥ 1) → hypothesis 0 < d for the p_err clause only; reason: at d = 0 there is no state, the protocol class is empty and the infimum or supremum takes a junk value
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eqs. (40) and (85), p. 10

import Mathlib
import Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite

open scoped ENNReal

namespace TeleMetrology

/-- **Eqs. (39), (40) and (85)**, pp. 10, 14 (arXiv:1609.02160v3): bounds for programmable
channels `E(ρ) = U(ρ ⊗ σ_E)` with a common CPTP processor `U` (finite dimension).

(a) For programme states `σ_θ` (`θ ∈ Θ`) and every valid protocol with `n` probings,
`F[ρ^n_ab(θ), ρ^n_ab(θ')] ≥ F(σ_θ, σ_{θ'})^n` (Eq. (39)), and
`Ī^n_θ ≤ n · 8[1 − F(σ_θ, σ_{θ+dθ})]/dθ²` (Eq. (40)).
(b) For programme states `σ₀, σ₁` and every valid protocol,
`p(k' ≠ k|P) ≥ [1 − D(σ₀^{⊗n}, σ₁^{⊗n})]/2` (Eq. (85)); the bound also applies to `p_err`. -/
theorem eq_40_85 (d d' : ℕ) (π : Type) [Fintype π] [DecidableEq π] (U : Chan (Fin d × π) (Fin d'))
    (hU : IsCPTP U) :
    (∀ (n : ℕ) (Θ : Set ℝ) (σ : ℝ → Matrix π π ℂ), (∀ t ∈ Θ, IsDensity (σ t)) →
      (∀ P : Protocol d d' n, P.IsValid → ∀ t ∈ Θ, ∀ t' ∈ Θ,
        rootFidelity (σ t) (σ t') ^ n ≤
          rootFidelity (P.output (progChan U (σ t))) (P.output (progChan U (σ t')))) ∧
      ∀ θ ∈ Θ, adaptiveQFI Θ (fun t => progChan U (σ t)) n θ ≤ n * qfi Θ σ θ) ∧
    (∀ (n : ℕ) (σ₀ σ₁ : Matrix π π ℂ), IsDensity σ₀ → IsDensity σ₁ →
      (∀ P : Protocol d d' n, P.IsValid →
        (1 - traceDistance (tensorPow σ₀ n) (tensorPow σ₁ n)) / 2 ≤
          errProb P (progChan U σ₀) (progChan U σ₁)) ∧
      (0 < d → (1 - traceDistance (tensorPow σ₀ n) (tensorPow σ₁ n)) / 2 ≤
          perr (progChan U σ₀) (progChan U σ₁) n)) := by sorry

end TeleMetrology
