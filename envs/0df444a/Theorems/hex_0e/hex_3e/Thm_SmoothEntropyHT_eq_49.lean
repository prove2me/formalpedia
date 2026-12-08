-- Prove2me | Theorems.hex_0e.hex_3e.Thm_SmoothEntropyHT_eq_49
-- name    : SmoothEntropyHT.eq_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:34.237909+00:00
-- url     : https://prove2.me/theorems/0e3e8ad4-949e-565d-ab7f-33aec70dd71a
-- title:
--   Eq. (49) — $\tilde D^\varepsilon_{\max}\le D^\varepsilon_{\max}\le\tilde D^\varepsilon_{\max}-\log(1-\varepsilon^2)$ and $|\tilde D^\varepsilon_{\max}-D^\varepsilon_{\max}|\to0$
-- statement:
--   For a state $\rho$, $\sigma\ge0$ and $\varepsilon\in(0,1)$,
--   $$\tilde D^\varepsilon_{\max}(\rho\|\sigma)\le D^\varepsilon_{\max}(\rho\|\sigma)\le\tilde D^\varepsilon_{\max}(\rho\|\sigma)-\log(1-\varepsilon^2)\qquad(49),$$
--   and $\lim_{\varepsilon\searrow0}|\tilde D^\varepsilon_{\max}(\rho\|\sigma)-D^\varepsilon_{\max}(\rho\|\sigma)|=0$: for every $\delta>0$, for all small enough $\varepsilon>0$ each of the two quantities is at most the other plus $\delta$.
--
--   Differences from the source:
--   - reading: lim_{eps ↘ 0} |D~^eps_max - D^eps_max| = 0 → for every delta > 0, eventually as eps ↘ 0, D^eps ≤ D~^eps + delta and D~^eps ≤ D^eps + delta; reason: both quantities can be +inf (e.g. supp rho not inside supp sigma); the printed absolute difference is then read as 0 when both are +inf, which is what the two inequalities say, and it is the usual |a - b| -> 0 when both are finite
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: D^eps_max and D~^eps_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max and D~^eps_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Eq. (49): comparison of D^ε_max with D̃^ε_max (Sec. VI), p. 16

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_b3.hex_4a.Def_SmoothEntropyHT_SubnormalizedSmoothing

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Eq. (49), p. 16: for a state `ρ`, `σ ≥ 0` and `ε ∈ (0, 1)`,
`D̃^ε_max(ρ‖σ) ≤ D^ε_max(ρ‖σ) ≤ D̃^ε_max(ρ‖σ) − log (1 − ε²)`; in particular
`lim_{ε ↘ 0} |D̃^ε_max(ρ‖σ) − D^ε_max(ρ‖σ)| = 0`, stated as: for every `δ > 0`, for all small
enough `ε > 0` each of the two quantities is at most the other plus `δ` (two equal infinite values
are at distance `0`). -/
theorem eq_49 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : σ.PosSemidef) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      DsmoothTilde ε ρ σ ≤ Dsmooth ε ρ σ ∧
        Dsmooth ε ρ σ ≤ DsmoothTilde ε ρ σ - ((Real.logb 2 (1 - ε ^ 2) : ℝ) : EReal)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Dsmooth ε ρ σ ≤ DsmoothTilde ε ρ σ + (δ : EReal) ∧
        DsmoothTilde ε ρ σ ≤ Dsmooth ε ρ σ + (δ : EReal) := by sorry

end SmoothEntropyHT
