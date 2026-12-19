-- Prove2me | Theorems.hex_43.hex_3f.Thm_ReputationExit_proposition_4_static
-- name    : ReputationExit.proposition_4_static
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:40:23.849839+00:00
-- url     : https://prove2.me/theorems/433f6697-cde1-5a00-8c45-5b47651fa771
-- title:
--   Chain-store game: Nash correspondence, commitment payoff K and static payoff 2ε/(1−ε)
-- statement:
--   These are the **static computations in the proof of Proposition 4** (the chain-store game with exit) of Luo, *Reputation in the Shadow of Exit* (p. 34).
--
--   In the chain-store game an entrant chooses In or Out and the incumbent chooses Fight ($F$, action $1$) or Accommodate ($A$, action $0$). The payoffs are those of Table 1, and the survival probabilities are $\varepsilon$ after In and $1-\eta$, resp. $1-\eta/2$, after Out followed by Fight, resp. Accommodate. Let $\delta,\varepsilon,\eta\in(0,1)$ and write
--   $$K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad V_0(\varepsilon)=\frac{2\varepsilon}{1-\varepsilon},\qquad \varepsilon_s=\frac{K}{K+2}.$$
--   Then:
--
--   1. **Nash correspondence.** If the incumbent fights with probability $\beta\in[0,1]$, then
--   $$N(\beta F)=\begin{cases}\{\text{In}\} & \beta<\tfrac12,\\ \Delta(\{\text{In},\text{Out}\}) & \beta=\tfrac12,\\ \{\text{Out}\} & \beta>\tfrac12.\end{cases}$$
--   2. **Commitment payoff.** Every $\alpha\in N(F)$ gives the incumbent the repeated value $K$; that is, $\min_{N(F)}$ and $\max_{N(F)}$ of the repeated value at $F$ both equal $K$.
--   3. **Static payoff.** Every $\alpha\in N(A)$ gives the repeated value $V_0(\varepsilon)$ at $A$.
--   4. **Stackelberg threshold.** $V_0(\varepsilon)<K$ if and only if $\varepsilon<\varepsilon_s$, so $F$ is the Stackelberg action exactly when $\varepsilon<\varepsilon_s$.
--
--   Here the repeated value of $(\alpha,c)$ is $\mathbb E_\alpha[f v]/(1-\mathbb E_\alpha[f])$, the undiscounted payoff from repeating $(\alpha,c)$ forever.
--
--   These facts drive the equilibrium constructions of [Proposition 4](p2m:theorem/d1df9d69-f8fa-5ace-8715-23f05ab8e714).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 4, p. 34

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Proposition 4, p. 34: the entrant's Nash correspondence, the commitment payoff `K`, the static payoff `V_0(ε)`, and the Stackelberg threshold `ε_s`. -/
theorem proposition_4_static (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ α,
      α ∈ (game δ ε η).toEnv.resp ((game δ ε η).toEnv.binary β (fight δ ε η)) ↔
        ((β < 1 / 2 → ((α 0 : Measure EntrantAction) {.in_}).toReal = 1) ∧
          (1 / 2 < β → ((α 0 : Measure EntrantAction) {.in_}).toReal = 0))) ∧
    (game δ ε η).toEnv.lowerResp 1 (fight δ ε η) = K δ η ∧
    (game δ ε η).toEnv.upperResp 1 (fight δ ε η) = K δ η ∧
    (game δ ε η).toEnv.lowerResp 1 (game δ ε η).toEnv.zero = 2 * ε / (1 - ε) ∧
    (game δ ε η).toEnv.upperResp 1 (game δ ε η).toEnv.zero = 2 * ε / (1 - ε) ∧
    (2 * ε / (1 - ε) < K δ η ↔ ε < epsilonS δ η) := by sorry

end ReputationExit
