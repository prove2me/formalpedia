-- Prove2me | Theorems.hex_3b.hex_41.Thm_OpRiskInspection_RandomVsPeriodic_random_value_char
-- name    : OpRiskInspection.RandomVsPeriodic.random_value_char
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:21.765831+00:00
-- url     : https://prove2.me/theorems/3b41588c-4cf6-5313-8fcf-dcfc657a603e
-- title:
--   Achievable payoffs of random inspection in normalized form
-- statement:
--   Under the standing assumptions, fix an inspection cost $K>0$ and write $\beta=L\lambda/(cr)$, $k=Kr/c$. Notation: $\psi(z)=z$ for $z\le1$ and $\psi(z)=1+\log z$ for $z\ge1$; $h(\varepsilon)=1/(e^{\varepsilon}-1)$; $C_R(\varepsilon)=\psi(\beta\varepsilon/(1+\varepsilon))$, $C_D^0(\varepsilon)=\beta(1-\varepsilon/(e^{\varepsilon}-1))$, $C_D^A(\varepsilon)=1-\varepsilon/(e^{\varepsilon}-1)+\psi(\beta(1-e^{-\varepsilon})/2)$ and $C_D=\min(C_D^0,C_D^A)$ (definition `OpRiskInspection_RandomVsPeriodic_Normalized`).
--
--   For the random inspection law (exponential intervals of rate $v$):
--
--   1. every achievable principal payoff $x$ satisfies, for some $\varepsilon>0$,
--   $$x\le\frac{\bar\mu-c\,\big(C_R(\varepsilon)+k\,h(\varepsilon)\big)}{r};$$
--   2. for every $\varepsilon>0$ the value $\big(\bar\mu-c\,(C_R(\varepsilon)+k\,h(\varepsilon))\big)/r$ is an achievable payoff (attained at frequency $v=r/\varepsilon$, with the agent's best response and binding participation).
--
--   Thus the optimal random-policy payoff is the supremum over $\varepsilon$ of this normalized expression, reducing the policy comparison to a one-dimensional problem.
-- source:
--   Kim and Xu, Operational Risk Management: Optimal Inspection Policy, SSRN 3491006 (July 2023), Proposition 4 p. 17 and its proof pp. ec30-ec33; payoff branches (EC.2), (EC.4) pp. ec5-ec6

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized

namespace OpRiskInspection.RandomVsPeriodic

/-- Achievable payoffs of the random policy, in normalized form with `ε = r/v`,
`β = Lλ/(cr)` and `k = Kr/c`: every achievable payoff is bounded by the normalized optimal
value at some `ε`, and that value is achievable for every `ε > 0`. -/
theorem random_value_char (p : Params) (hp : Standing p) (K : ℝ) (hK : 0 < K) :
    (∀ x, Achievable p K randomLaw x → ∃ ε, 0 < ε ∧
      x ≤ (mubar p - p.c * (costR (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r) ∧
    (∀ ε, 0 < ε → Achievable p K randomLaw
      ((mubar p - p.c * (costR (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r)) := by sorry

end OpRiskInspection.RandomVsPeriodic
