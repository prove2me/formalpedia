-- Prove2me | Theorems.hex_3c.hex_ea.Thm_SmoothEntropyHT_theorem_11_tilde
-- name    : SmoothEntropyHT.theorem_11_tilde
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:43.679399+00:00
-- url     : https://prove2.me/theorems/3ceaaa60-b85a-5a84-a9c3-51041234bd17
-- title:
--   Sec. VI — Theorem 11 in the smoothing $\tilde D^\varepsilon_{\max}$
-- statement:
--   Let $\rho,\sigma$ be states with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $0<\varepsilon'<\varepsilon<1$. Then
--   $$\tilde D^{g(\varepsilon)}_{\max}(\rho\|\sigma)\le-\log\beta_{1-\varepsilon}(\rho\|\sigma)\le\tilde D^{\varepsilon'}_{\max}(\rho\|\sigma)+\log\frac1{\varepsilon-\varepsilon'}-\log(1-(\varepsilon')^2),\qquad g(\varepsilon)=\sqrt{\varepsilon(2-\varepsilon)}.$$
--
--   Differences from the source:
--   - reading: '0 < eps' < eps' → 0 < eps' < eps < 1; reason: the bounds are derived from Theorem 11, which assumes eps < 1; g(eps) and beta_{1-eps} need eps ≤ 1
--   - encoding: min in the definition of beta_eps (p. 7) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: D~^eps_max and -log beta with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D~^eps_max and -log beta valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Sec. VI: Theorem 11 in the D̃^ε_max smoothing (PDF 17), p. 17

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_ce.hex_39.Def_SmoothEntropyHT_HypothesisTesting
import Definitions.hex_b3.hex_4a.Def_SmoothEntropyHT_SubnormalizedSmoothing

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Sec. VI, p. 17: Theorem 11 in the smoothing `D̃^ε_max` of [43]: for states `ρ, σ` with
`supp ρ ⊆ supp σ` and `0 < ε' < ε < 1`,
`D̃^{g(ε)}_max(ρ‖σ) ≤ −log β_{1−ε}(ρ‖σ) ≤ D̃^{ε'}_max(ρ‖σ) + log (1/(ε − ε')) − log (1 − (ε')²)`,
`g(ε) = √(ε(2 − ε))`. -/
theorem theorem_11_tilde {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hsupp : SuppLE ρ σ)
    (ε' ε : ℝ) (h0 : 0 < ε') (h1 : ε' < ε) (h2 : ε < 1) :
    DsmoothTilde (Real.sqrt (ε * (2 - ε))) ρ σ ≤ -elog2 (betaOpt (1 - ε) ρ σ) ∧
      -elog2 (betaOpt (1 - ε) ρ σ) ≤ DsmoothTilde ε' ρ σ +
        ((Real.logb 2 (1 / (ε - ε')) - Real.logb 2 (1 - ε' ^ 2) : ℝ) : EReal) := by sorry

end SmoothEntropyHT
