-- Prove2me | Theorems.hex_37.hex_ba.Thm_SmoothEntropyHT_corollary_9
-- name    : SmoothEntropyHT.corollary_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:51.313429+00:00
-- url     : https://prove2.me/theorems/37baaf04-731d-5401-9c78-6e4374e3d46e
-- title:
--   Corollary 9 — $\lim_{\varepsilon\to0}\limsup_n\frac1nD^\varepsilon_{\max}(\rho^{\otimes n}\|\sigma^{\otimes n})=D(\rho\|\sigma)$
-- statement:
--   For states $\rho,\sigma$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$,
--   $$\lim_{\varepsilon\to0}\limsup_{n\to\infty}\frac1nD^\varepsilon_{\max}(\rho^{\otimes n}\|\sigma^{\otimes n})=D(\rho\|\sigma)\qquad(10);$$
--   the limit as $\varepsilon\searrow0$ exists and has this value.
--
--   Differences from the source:
--   - reading: lim as eps -> 0 → limit along eps -> 0 from above (nhdsWithin 0 (Ioi 0)); reason: D^eps_max is defined for 0 <= eps <= 1 (Definition 2)
--   - encoding: (1/n) for n in N = {1, 2, ...} → (n : ℝ)⁻¹ for every n, the n = 0 term being 0; reason: a limsup does not depend on finitely many terms
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: the divergences and the limsup with values in [-inf, +inf] (log 0 = -inf, +inf off support) → the divergences and the limsup valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Corollary 9, p. 6

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Corollary 9, Eq. (10), p. 6: for states `ρ, σ` with `supp ρ ⊆ supp σ`,
`lim_{ε → 0} limsup_{n → ∞} (1/n) D^ε_max(ρ^{⊗n} ‖ σ^{⊗n}) = D(ρ‖σ)`
(the limit `ε ↘ 0` exists and has this value). -/
theorem corollary_9 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hsupp : SuppLE ρ σ) :
    Tendsto (fun ε : ℝ => limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
        Dsmooth ε (tensorPow n ρ) (tensorPow n σ)) atTop)
      (𝓝[>] 0) (𝓝 (relEnt ρ σ)) := by sorry

end SmoothEntropyHT
