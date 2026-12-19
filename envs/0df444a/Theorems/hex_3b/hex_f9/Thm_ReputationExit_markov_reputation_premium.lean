-- Prove2me | Theorems.hex_3b.hex_f9.Thm_ReputationExit_markov_reputation_premium
-- name    : ReputationExit.markov_reputation_premium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:04.974483+00:00
-- url     : https://prove2.me/theorems/3bf906c3-719c-53df-a06e-465025461b4b
-- title:
--   Reputation premium: every Markov payoff with reputation beats every complete-information Markov payoff
-- statement:
--   This is the second takeaway of Theorem 1 in Luo, *Reputation in the Shadow of Exit*. On p. 15 the source writes: "Second, it shows (relative to Proposition 2) the long-run player attains a strictly higher payoff when they have incentives for reputation formation than their best Markov payoff in the game without reputation." The introduction (pp. 3–4) puts it similarly: the Markov refinement "selects a payoff for the long-run player which is strictly higher than their best Markov payoff in the complete information game without reputational incentives."
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and satisfying Assumption 1. Let $c^*$ be a lower Stackelberg action, and assume strict $c^*$ incentive compatibility (Assumption 2), all without discounting. Write:
--
--   - $\underline U^M(\mu_0)$ and $\bar U^M(\mu_0)$ for the lowest and highest Markov perfect equilibrium payoffs of the rational type when the prior probability of rationality is $\mu_0(\omega_R)$;
--   - $V_*$ for the lower Stackelberg payoff and $\bar V_0$ for the largest static Nash payoff.
--
--   Then for every prior $\mu_0(\omega_R)=p\in(0,1)$:
--
--   1. without reputation, $\bar U^M(1)=\bar V_0$ (Proposition 2);
--   2. with reputation, $\underline U^M(p)=V_*$ (Theorem 1);
--   3. consequently,
--   $$\bar U^M(1)\;<\;\underline U^M(p):$$
--   the worst Markov payoff with reputational incentives strictly exceeds the best Markov payoff of the complete-information game.
--
--   Part 3 combines parts 1 and 2 with the commitment gap $\bar V_0<V_*$ (p. 11).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 3.3, discussion after Theorem 1, p. 15; Introduction, pp. 3-4; Proposition 2, p. 12; remark after Assumption 2, p. 11

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, discussion of Theorem 1, p. 15: "it shows (relative to Proposition 2) the long-run player attains a strictly higher payoff when they have incentives for reputation formation than their best Markov payoff in the game without reputation." -/
theorem markov_reputation_premium {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    G.toEnv.upperMarkov cstar 1 1 = G.toEnv.upperStatic 1 ∧
    G.toEnv.lowerMarkov cstar 1 p = G.toEnv.lowerStackelberg 1 ∧
    G.toEnv.upperMarkov cstar 1 1 < G.toEnv.lowerMarkov cstar 1 p := by sorry

end ReputationExit
