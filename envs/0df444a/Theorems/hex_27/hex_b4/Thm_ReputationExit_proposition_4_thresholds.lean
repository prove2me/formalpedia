-- Prove2me | Theorems.hex_27.hex_b4.Thm_ReputationExit_proposition_4_thresholds
-- name    : ReputationExit.proposition_4_thresholds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:02.323718+00:00
-- url     : https://prove2.me/theorems/27b4c967-53ae-51d4-b56e-0c715badffff
-- title:
--   Chain-store game: the thresholds ε̄ < ε_s < 1 − η and the In/Out incentive constraints
-- statement:
--   These are the **threshold computations in the proof of Proposition 4** (the chain-store game with exit) of Luo, *Reputation in the Shadow of Exit* (pp. 34–35).
--
--   Let $\delta\in(0,1)$, $\varepsilon\in(0,1)$ and $\eta\in(0,\tfrac13]$. Write
--   $$K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac{K}{K+2},\qquad \bar\varepsilon=1-\frac2K,\qquad V_0(\varepsilon)=\frac{2\varepsilon}{1-\varepsilon}.$$
--   Then:
--
--   1. $K>2$;
--   2. $0<\bar\varepsilon<\varepsilon_s<1-\eta$;
--   3. **In constraint:** $\varepsilon K>\varepsilon\,(2+V_0(\varepsilon))$ if and only if $\varepsilon<\bar\varepsilon$;
--   4. $2+V_0(\bar\varepsilon)=K$;
--   5. **Out constraint:** if $\varepsilon\le\bar\varepsilon$, then
--   $$(1-\eta)\big((2-\delta)+K\big)>\Big(1-\frac\eta2\Big)\big(2+V_0(\varepsilon)\big).$$
--
--   Items 3 and 5 are the incentive constraints of Fight against an entrant who plays In, resp. Out. Together they show that strict Fight-incentive compatibility holds exactly when $\varepsilon<\bar\varepsilon$. Item 2 places $\bar\varepsilon$ strictly inside the range $\varepsilon<\varepsilon_s$ where Fight is the Stackelberg action. These facts underlie the case split of [Proposition 4](p2m:theorem/d1df9d69-f8fa-5ace-8715-23f05ab8e714).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 4, pp. 34-35

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Proposition 4, pp. 34-35: the thresholds `\bar ε < ε_s < 1 - η`, the In and Out incentive constraints. -/
theorem proposition_4_thresholds (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    2 < K δ η ∧
    0 < epsilonBar δ η ∧ epsilonBar δ η < epsilonS δ η ∧ epsilonS δ η < 1 - η ∧
    (ε * (2 + 2 * ε / (1 - ε)) < ε * K δ η ↔ ε < epsilonBar δ η) ∧
    2 + 2 * epsilonBar δ η / (1 - epsilonBar δ η) = K δ η ∧
    (ε ≤ epsilonBar δ η →
      (1 - η / 2) * (2 + 2 * ε / (1 - ε)) < (1 - η) * ((2 - δ) + K δ η)) := by sorry

end ReputationExit
