-- Prove2me | Theorems.hex_23.hex_90.Thm_SmoothEntropyHT_theorem_14
-- name    : SmoothEntropyHT.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:52.979481+00:00
-- url     : https://prove2.me/theorems/2390c479-8030-571b-8449-4eac3f7d8f55
-- title:
--   Theorem 14 — finite-$n$ bounds (19)–(20) and the $\varepsilon$-independent relative-entropy QAEP (21)
-- statement:
--   Let $\rho,\sigma$ be states with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $\eta=1+\operatorname{Tr}\rho^{3/2}\sigma^{-1/2}+\operatorname{Tr}\rho^{1/2}\sigma^{1/2}$. For every $0<\varepsilon<\varepsilon'<1$ and every $n\ge1$,
--   $$\frac1nD^\varepsilon_{\max}(\rho^{\otimes n}\|\sigma^{\otimes n})\le D(\rho\|\sigma)+\frac1{\sqrt n}4\sqrt2(\log\eta)\log\big(1-\sqrt{1-\varepsilon^2}\big)^{-1}\qquad(19)$$
--   $$\frac1nD^\varepsilon_{\max}(\rho^{\otimes n}\|\sigma^{\otimes n})\ge D(\rho\|\sigma)-\frac1{\sqrt n}4\sqrt2(\log\eta)\log(1-\varepsilon')^{-1}-\frac1n\log\frac1{\varepsilon'-\varepsilon}\qquad(20)$$
--   and $\lim_{n\to\infty}\frac1nD^\varepsilon_{\max}(\rho^{\otimes n}\|\sigma^{\otimes n})=D(\rho\|\sigma)$ for every $\varepsilon\in(0,1)$ (21). All logarithms, including $\log\eta$, are base 2.
--
--   Differences from the source:
--   - reading: sigma^{-1/2} in eta → the generalized inverse square root on supp sigma (rpowM σ (-1/2), 0^t = 0); reason: the paper allows singular sigma (only supp rho ⊆ supp sigma is assumed), and this is the standard meaning of sigma^{-1/2} in [2]
--   - encoding: every n in N → every n : ℕ with 1 ≤ n; reason: the paper's N starts at 1; 1/sqrt n is undefined at n = 0
--   - encoding: lim_n (21) → Tendsto along all n : ℕ, the n = 0 term being 0; reason: a limit does not depend on finitely many terms
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: D^eps_max and D (finite here) with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max and D (finite here) valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Theorem 14, p. 9

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Theorem 14, Eqs. (19)–(21), p. 9: for states `ρ, σ` with `supp ρ ⊆ supp σ`, put
`η = 1 + Tr ρ^{3/2} σ^{−1/2} + Tr ρ^{1/2} σ^{1/2}` (`σ^{−1/2}` the generalized inverse on
`supp σ`). For every `0 < ε < ε' < 1` and every `n ≥ 1`,
(19) `(1/n) D^ε_max(ρ^{⊗n}‖σ^{⊗n}) ≤ D(ρ‖σ) + (1/√n) 4√2 (log η) log (1 − √(1 − ε²))⁻¹`,
(20) `(1/n) D^ε_max(ρ^{⊗n}‖σ^{⊗n}) ≥ D(ρ‖σ) − (1/√n) 4√2 (log η) log (1 − ε')⁻¹
        − (1/n) log (1/(ε' − ε))`;
and (21) `lim_n (1/n) D^ε_max(ρ^{⊗n}‖σ^{⊗n}) = D(ρ‖σ)` for every `ε ∈ (0, 1)`. -/
theorem theorem_14 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hsupp : SuppLE ρ σ) :
    let η : ℝ := 1 + rtr (rpowM ρ (3 / 2) * rpowM σ (-1 / 2)) +
      rtr (rpowM ρ (1 / 2) * rpowM σ (1 / 2))
    (∀ ε ε' : ℝ, 0 < ε → ε < ε' → ε' < 1 → ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ)⁻¹ : ℝ) : EReal) * Dsmooth ε (tensorPow n ρ) (tensorPow n σ) ≤
          relEnt ρ σ + ((1 / Real.sqrt n * (4 * Real.sqrt 2 * Real.logb 2 η *
            Real.logb 2 (1 - Real.sqrt (1 - ε ^ 2))⁻¹) : ℝ) : EReal) ∧
      relEnt ρ σ - ((1 / Real.sqrt n * (4 * Real.sqrt 2 * Real.logb 2 η *
            Real.logb 2 (1 - ε')⁻¹) + 1 / (n : ℝ) * Real.logb 2 (1 / (ε' - ε)) : ℝ) : EReal) ≤
          (((n : ℝ)⁻¹ : ℝ) : EReal) * Dsmooth ε (tensorPow n ρ) (tensorPow n σ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * Dsmooth ε (tensorPow n ρ) (tensorPow n σ))
        atTop (𝓝 (relEnt ρ σ)) := by sorry

end SmoothEntropyHT
