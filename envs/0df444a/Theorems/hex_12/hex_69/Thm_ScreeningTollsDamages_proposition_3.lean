-- Prove2me | Theorems.hex_12.hex_69.Thm_ScreeningTollsDamages_proposition_3
-- name    : ScreeningTollsDamages.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:13.902729+00:00
-- url     : https://prove2.me/theorems/1269bcb0-54c5-568f-9eb6-8cc8786df0d5
-- title:
--   Proposition 3 — an agent-optimal randomized selection can be purified, preserving both goods' use, tolls, utilities and the objective
-- statement:
--   Let $F$ be a nonatomic type distribution on $[0,1]^2$. Fix compact menus $M_A, M_B \subseteq [0,1] \times [0,1]$ and let $\sigma$ be an agent-optimal selection rule satisfying the supply constraints. Then there is a measurable $\tilde m : [0,1]^2 \to \Omega$ such that the deterministic rule $\tilde\sigma_{a,b} = \delta_{\tilde m(a,b)}$ satisfies $\int \tilde\sigma_{a,b}(\{A\} \times M_A)\,dF = \int \sigma_{a,b}(\{A\} \times M_A)\,dF$, the same for $B$, $\int \kappa(\tilde m)\,dF = \int\int_\Omega \kappa\,d\sigma_{a,b}\,dF$, and $u_{a,b}(\tilde m(a,b)) = \int_\Omega u_{a,b}\,d\sigma_{a,b}$ for every $(a,b)$. Consequently the objective $\int (u + \gamma\kappa)\,dF$ is the same for every $\gamma \in [0,1]$.
--
--   Differences from the source:
--   - encoding: options ω ∈ Ω and the deterministic rule σ̃ = δ_{m̃} → options coded (ℓ, x, c) ∈ Fin 3 × ℝ × ℝ with ∅ = (0,0,0); σ̃ given through m̃ (σ̃_{a,b}(E) = δ_{m̃(a,b)}(E)); reason: a relabelling; no instance changes
--   - reading: the same value of the designer's objective → ∫ (u + γκ)(m̃) dF = ∫∫ (u + γκ) dσ dF for every γ ∈ [0,1]; reason: (O) with tolls counted at γ ∈ [0,1] (p. 7)
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Proposition 3, p. 35

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_36.hex_ee.Def_ScreeningTollsDamages_SelectionRule

open MeasureTheory ProbabilityTheory

namespace ScreeningTollsDamages

/-- **Proposition 3** (arXiv:2508.04456v6, Proposition 3, p. 35). Fix compact menus
`M_A, M_B ⊆ [0, 1] × [0, 1]`, and let `σ` be an agent-optimal selection rule satisfying the supply
constraints. Then there exists a deterministic selection rule `σ̃ = δ_{m̃(a,b)}` for some
measurable map `m̃ : [0, 1]² → Ω` such that
`∫ σ̃({A} × M_A) dF = ∫ σ({A} × M_A) dF`, `∫ σ̃({B} × M_B) dF = ∫ σ({B} × M_B) dF`,
`∫ κ(m̃) dF = ∫∫_Ω κ(ω) dσ_{a,b}(ω) dF`, and `u_{a,b}(m̃(a, b)) = ∫_Ω u_{a,b}(ω) dσ_{a,b}(ω)` for
every `(a, b)`. Consequently, the deterministic selection rule has the same aggregate use of each
good, the same aggregate toll, and the same value of the designer's objective.

**Formalization Note** `F` is the baseline nonatomic type distribution on `[0, 1]²` (p. 6). A
menu point is `(ℓ, x, c) ∈ Fin 3 × ℝ × ℝ` (`ℓ = 0, 1, 2` for `∅, A, B`; `∅ = (0, 0, 0)`). The
deterministic rule is given by `m̃` (`σ̃_{a,b}(E) = δ_{m̃(a,b)}(E)`); the last clause is the
objective (O) `∫ (u + γ κ) dF` for every `γ ∈ [0, 1]`. -/
theorem proposition_3 (μ : Measure (ℝ × ℝ)) (hμ : IsTypeDist (typeSquare 1) μ) (sA sB : ℝ)
    (MA MB : Set (ℝ × ℝ)) (hMA : IsCompact MA) (hMB : IsCompact MB)
    (hMA1 : MA ⊆ typeSquare 1) (hMB1 : MB ⊆ typeSquare 1) (σ : Kernel (ℝ × ℝ) OptPt)
    (hσ : IsSelectionRule MA MB σ) (hopt : IsAgentOptimal MA MB σ)
    (hS : SelectionSupply μ sA sB MA MB σ) :
    ∃ m : ℝ × ℝ → OptPt, Measurable m ∧ (∀ p ∈ typeSquare 1, m p ∈ OmegaSet MA MB) ∧
      ∫⁻ p, Measure.dirac (m p) ({(1 : Fin 3)} ×ˢ MA) ∂μ = ∫⁻ p, σ p ({(1 : Fin 3)} ×ˢ MA) ∂μ ∧
      ∫⁻ p, Measure.dirac (m p) ({(2 : Fin 3)} ×ˢ MB) ∂μ = ∫⁻ p, σ p ({(2 : Fin 3)} ×ˢ MB) ∂μ ∧
      ∫ p, optToll (m p) ∂μ = ∫ p, (∫ ω, optToll ω ∂(σ p)) ∂μ ∧
      (∀ p ∈ typeSquare 1, optUtil p (m p) = ∫ ω, optUtil p ω ∂(σ p)) ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∫ p, (optUtil p (m p) + γ * optToll (m p)) ∂μ =
        ∫ p, (∫ ω, (optUtil p ω + γ * optToll ω) ∂(σ p)) ∂μ := by sorry

end ScreeningTollsDamages
