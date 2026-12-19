-- Prove2me | Theorems.hex_45.hex_bb.Thm_ReputationExit_theorem_1_converse_pure_separating
-- name    : ReputationExit.theorem_1_converse_pure_separating
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:28:17.755903+00:00
-- url     : https://prove2.me/theorems/45bbbbbf-d301-5bbe-81ee-9c459182508d
-- title:
--   Theorem 1 converse, IC failing at β = 1: pure Markov equilibria separate at the start
-- statement:
--   This is the second step of the **third case of the converse of Theorem 1** of Luo, *Reputation in the Shadow of Exit*, in which incentive compatibility fails at $\beta=1$. The source says: "The only other pure Markov equilibrium gives the long-run player a payoff at most $f(a,0)[v(a,0)+\bar V_0]$ for $a\in N(\mu_0(\omega_{c^*})c^*)$." The statement is proved at an arbitrary fixed discount factor $\delta\in(0,1]$.
--
--   The setting and notation are those of [theorem_1_converse_no_pooling](p2m:theorem/74dec1aa-32e9-5761-8998-21fc5eaa8def). Assume, for every $a\in N(c^*)$,
--   $$\mathrm{rv}_\delta(a,c^*)<f(a,0)\big[v(a,0)+\delta\,\underline V_0(\delta)\big].$$
--   Let $\mu_0(\omega_R)=p\in(0,1)$, and let $(\sigma,\mu)$ be a Markov perfect equilibrium in which the rational type plays a pure action at the initial history. Then:
--
--   1. that action is $0$, so the rational type separates immediately;
--   2. there are $a\in N\big((1-p)\,c^*\big)$ and $w\in[\underline V_0(\delta),\bar V_0(\delta)]$ with
--   $$U(\sigma)=f(a,0)\big[v(a,0)+\delta\,w\big],$$
--   where $f(a,0)[v(a,0)+\delta w]$ abbreviates $\mathrm{pay}(a,0)+\delta\,\mathrm{surv}(a,0)\,w$.
--
--   Here $(1-p)c^*$ is the lottery that plays $c^*$ with probability $1-p=\mu_0(\omega_{c^*})$ and $0$ otherwise. It is what the short-run players face when only the commitment type plays $c^*$. In particular the payoff is at most $f(a,0)[v(a,0)+\delta\bar V_0(\delta)]$, as in the source.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Theorem 1 (Converse), third case, pp. 33-34; Appendix B.3, pp. 41-42

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34 ("The only other pure Markov equilibrium gives the long-run player a payoff at most f(a,0)[v(a,0)+\bar V_0] for a ∈ N(μ0(ω_{c*})c*)"), at a fixed discount factor (Appendix B.3). -/
theorem theorem_1_converse_pure_separating {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hfail : ∀ a ∈ G.toEnv.resp (PMF.pure cstar),
      G.toEnv.repeatedValue δ a cstar <
        G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * G.toEnv.lowerStatic δ))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hm : G.toEnv.IsMarkovPerfect cstar δ p σ μ) (hpure : ∃ c, σ.long [] = PMF.pure c) :
    σ.long [] = PMF.pure G.toEnv.zero ∧
    ∃ a ∈ G.toEnv.resp (G.toEnv.binary (1 - p) cstar),
      ∃ w ∈ Set.Icc (G.toEnv.lowerStatic δ) (G.toEnv.upperStatic δ),
        G.toEnv.eqPayoff δ σ = G.toEnv.pay a G.toEnv.zero + δ * (G.toEnv.surv a G.toEnv.zero * w) := by sorry

end ReputationExit
