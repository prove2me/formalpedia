-- Prove2me | Theorems.hex_0a.hex_a8.Thm_GenEntropies_lemma_A_2
-- name    : GenEntropies.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:08.377582+00:00
-- url     : https://prove2.me/theorems/0aa8dea9-7474-5ebd-a99a-a81e11796eb4
-- title:
--   Lemma A.2: $D^{\epsilon+\delta}_H(\rho\|\sigma)+\log\frac{\epsilon}{\epsilon+\delta}\le D^\epsilon_H(\tilde\rho\|\sigma)$ when $D(\rho,\tilde\rho)\le\delta$
-- statement:
--   Let $\rho,\tilde\rho\in\mathcal S_\le(\mathcal H)$ with $D(\rho,\tilde\rho)\le\delta$ for some $\delta\ge0$. Then for every $\sigma\succeq0$ and $\varepsilon>0$: $D^{\varepsilon+\delta}_H(\rho\|\sigma)+\log\frac{\varepsilon}{\varepsilon+\delta}\le D^\varepsilon_H(\tilde\rho\|\sigma)$.
--
--   Differences from the source:
--   - reading: ε implicit in Lemma A.2 → every ε > 0; reason: the definition (5) needs ε > 0; values ε + δ > Tr ρ give D_H = −∞ by convention, consistent with the proof
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Lemma A.2, p. 16

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Lemma A.2, arXiv:1211.3141v2, p. 16, Eq. (95). For `ρ, ρ̃ ∈ S≤(H)` with `D(ρ, ρ̃) ≤ δ`,
`δ ≥ 0`, any `σ ≥ 0` and `ε > 0`: `D^{ε+δ}_H(ρ‖σ) + log(ε/(ε + δ)) ≤ D^ε_H(ρ̃‖σ)`. -/
theorem lemma_A_2 {d : Type*} [Fintype d] [DecidableEq d] (ρ ρ' σ : Matrix d d ℂ)
    (hρ : IsSubState ρ) (hρ' : IsSubState ρ') (δ : ℝ) (hδ : 0 ≤ δ)
    (hD : genTraceDist ρ ρ' ≤ δ) (hσ : σ.PosSemidef) (ε : ℝ) (hε : 0 < ε) :
    DH (ε + δ) ρ σ + ((Real.logb 2 (ε / (ε + δ)) : ℝ) : EReal) ≤ DH ε ρ' σ := by sorry

end GenEntropies
