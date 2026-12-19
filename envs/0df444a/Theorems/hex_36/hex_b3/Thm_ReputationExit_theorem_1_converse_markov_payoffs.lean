-- Prove2me | Theorems.hex_36.hex_b3.Thm_ReputationExit_theorem_1_converse_markov_payoffs
-- name    : ReputationExit.theorem_1_converse_markov_payoffs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:52.599706+00:00
-- url     : https://prove2.me/theorems/36b3ffa5-a5a8-5451-be33-e20ff01c4c00
-- title:
--   Theorem 1 converse, IC failing at β = 1: the form of every Markov equilibrium payoff
-- statement:
--   This is the **third case of the converse of Theorem 1** of Luo, *Reputation in the Shadow of Exit*, in which incentive compatibility fails at $\beta=1$, carried as far as it goes without monotonicity. It covers the pure and the mixed Markov equilibria of the source's argument at once. The statement is proved at an arbitrary fixed discount factor $\delta\in(0,1]$.
--
--   The setting and notation are those of [theorem_1_converse_no_pooling](p2m:theorem/74dec1aa-32e9-5761-8998-21fc5eaa8def). Assume, for every $a\in N(c^*)$,
--   $$\mathrm{rv}_\delta(a,c^*)<f(a,0)\big[v(a,0)+\delta\,\underline V_0(\delta)\big].$$
--   Then for every prior $\mu_0(\omega_R)=p\in(0,1)$, every Markov perfect equilibrium $(\sigma,\mu)$ has a payoff of the form
--   $$U(\sigma)=f(a,0)\big[v(a,0)+\delta\,w\big]$$
--   where:
--
--   - $a\in N(\beta c^*)$ for some $\beta\in[1-p,1)$;
--   - $w\in[\underline V_0(\delta),\bar V_0(\delta)]$ is a static Nash payoff at $0$.
--
--   Here $f(a,0)[v(a,0)+\delta w]$ abbreviates $\mathrm{pay}(a,0)+\delta\,\mathrm{surv}(a,0)\,w$.
--
--   In words: the rational type separates with positive probability at the start, and is willing to do so. The short-run players face the lottery $\beta c^*$, with $\beta=1-p$ when the rational type separates for sure. The source concludes from this, using monotonicity, that the payoff stays below $V_*$. That comparison is not part of this statement; see the companion [pure case](p2m:theorem/45bbbbbf-d301-5bbe-81ee-9c459182508d).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), third case, pp. 33-34; Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34: the form of every Markov equilibrium payoff when IC fails at β = 1, at a fixed discount factor (Appendix B.3). -/
theorem theorem_1_converse_markov_payoffs {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    ∃ β ∈ Set.Ico (1 - p) 1, ∃ a ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
        G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by sorry

end ReputationExit
