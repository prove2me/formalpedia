-- Prove2me | Theorems.hex_14.hex_64.Thm_RainsStrongConverse_lemma_5
-- name    : RainsStrongConverse.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:07.019582+00:00
-- url     : https://prove2.me/theorems/146433cc-69fc-5353-affd-b35c11983ba1
-- title:
--   Lemma 5 — $\rho\le\gamma\rho'$ implies $\widetilde D_\alpha(\rho\|\sigma)\le\frac{\alpha}{\alpha-1}\log\gamma+\widetilde D_\alpha(\rho'\|\sigma)$
-- statement:
--   Let $\alpha>1$, $\rho,\rho'$ states and $\sigma$ positive semidefinite. If $\rho\le\gamma\rho'$ (Loewner order) for some $\gamma\ge1$ (the bound $\gamma\ge1$ is automatic, since $\operatorname{tr}(\gamma\rho'-\rho)=\gamma-1\ge0$), then
--   $$\widetilde D_\alpha(\rho\|\sigma)\ \le\ \frac{\alpha}{\alpha-1}\log\gamma+\widetilde D_\alpha(\rho'\|\sigma).$$
--
--   Differences from the source:
--   - encoding: ρ ≤ γρ′ → γρ′ − ρ positive semidefinite; reason: definition of the Loewner order; same instances
--   - encoding: γ ≥ 1 as a hypothesis → omitted; reason: γρ′ − ρ ≥ 0 with tr ρ = tr ρ′ = 1 gives γ − 1 = tr(γρ′ − ρ) ≥ 0, so the hypothesis excludes nothing; same instances
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Lemma 5, p. 7

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Lemma 5 (p. 7): let `α > 1`, `ρ, ρ′` states and `σ ≥ 0`. If `ρ ≤ γ ρ′`
for some `γ ≥ 1` (which follows from
`ρ ≤ γ ρ′` and `tr ρ = tr ρ′ = 1`), then `D̃_α(ρ‖σ) ≤ (α/(α−1)) log γ + D̃_α(ρ′‖σ)` (58). -/
theorem lemma_5 {h : Type} [Fintype h] [DecidableEq h] (α : ℝ) (hα : 1 < α)
    (ρ ρ' σ : Matrix h h ℂ) (hρ : IsDensity ρ) (hρ' : IsDensity ρ') (hσ : σ.PosSemidef)
    (γ : ℝ) (hle : ((γ : ℂ) • ρ' - ρ).PosSemidef) :
    sandwiched α h ρ σ ≤
      (((α / (α - 1)) * Real.logb 2 γ : ℝ) : EReal) + sandwiched α h ρ' σ := by sorry

end RainsStrongConverse
