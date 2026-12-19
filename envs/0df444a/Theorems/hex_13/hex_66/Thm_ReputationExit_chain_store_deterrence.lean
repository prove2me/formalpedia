-- Prove2me | Theorems.hex_13.hex_66.Thm_ReputationExit_chain_store_deterrence
-- name    : ReputationExit.chain_store_deterrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:45.514113+00:00
-- url     : https://prove2.me/theorems/1366e95b-74f7-55fa-9eef-f3d86b377ca0
-- title:
--   Chain store with exit: in every Markov equilibrium the incumbent always fights and entrants never enter
-- statement:
--   This is the behavioral prediction for the chain-store game stated after Proposition 4 in Luo, *Reputation in the Shadow of Exit* (Section 4, p. 19): "Finally, I am able to give a unique behavioral prediction in Markov strategies in this game in which the incumbent always fights and short-run players never enter (i.e. deterrence is successful)". The source obtains it, as in its proof of Proposition 4, by applying Theorem 1.
--
--   Consider the chain-store game with exit of Section 4. In each period an entrant chooses In or Out, and the incumbent chooses Fight or Accommodate (the action $0$). Stage payoffs are given by Table 1: the incumbent receives $0$ (In, Fight), $2$ (In, Accommodate), $2-\delta$ (Out, Fight) and $2$ (Out, Accommodate). The incumbent survives with probability $\varepsilon$ after entry, $1-\eta$ after (Out, Fight) and $1-\eta/2$ after (Out, Accommodate). Let
--   $$K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac{K}{K+2},\qquad \bar\varepsilon=1-\frac2K .$$
--   Assume $\delta\in(0,1)$, $\eta>0$ with $1-\eta\ge\frac23$, and $0<\varepsilon<\varepsilon_s$ with $\varepsilon<\bar\varepsilon$ (the case of part (1) of Proposition 4). The commitment type always fights, and the prior probability of the rational type is $p\in(0,1)$. Then:
--
--   1. a Markov perfect equilibrium exists;
--   2. in every Markov perfect equilibrium $(\sigma,\mu)$, at every history $h$ reached with positive probability, the rational incumbent fights for sure, $\sigma_L(h)=\delta_{\text{Fight}}$, and the entrant stays out for sure: $\sigma_S(h)(\text{In})=0$.
--
--   Deterrence is thus the unique Markov prediction. This contrasts with sequential equilibrium, where by part (3) of Proposition 4 the incumbent's payoff can be as low as $\varepsilon(2+K)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, discussion after Proposition 4, p. 19; Proof of Proposition 4, Appendix pp. 34-35; Theorem 1, p. 14

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory ChainStore

/-- Luo, arXiv:2404.18884v8, Section 4, p. 19: "I am able to give a unique behavioral prediction in Markov strategies in this game in which the incumbent always fights and short-run players never enter (i.e. deterrence is successful)". -/
theorem chain_store_deterrence (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η) (hbar : ε < epsilonBar δ η)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
    ∀ (σ : (game δ ε η).toEnv.Strategy) (μ : (game δ ε η).toEnv.History → ℝ),
      (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ →
      ∀ hist, 0 < (game δ ε η).toEnv.histProb σ.long σ.short hist →
        σ.long hist = PMF.pure (fight δ ε η) ∧
        ((σ.short hist 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
          {EntrantAction.in_} = 0 := by sorry

end ReputationExit
