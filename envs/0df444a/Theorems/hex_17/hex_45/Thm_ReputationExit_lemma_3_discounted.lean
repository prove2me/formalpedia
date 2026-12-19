-- Prove2me | Theorems.hex_17.hex_45.Thm_ReputationExit_lemma_3_discounted
-- name    : ReputationExit.lemma_3_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:43:28.114051+00:00
-- url     : https://prove2.me/theorems/17452dea-efdd-55c5-b92d-eddf33916d6e
-- title:
--   Lemma 3 at fixed $\delta$: Markov-perfect long-run play is pure
-- statement:
--   This is **Lemma 3** (purity of Markov-perfect long-run play) of Luo, *Reputation in the Shadow of Exit*, at an arbitrary fixed discount factor $\delta\in(0,1]$. Appendix B.3 uses it for the discounted game.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. Fix $\delta\in(0,1]$, a lower Stackelberg action $c^*$ for $\delta$ satisfying strict $c^*$ incentive compatibility at $\delta$, and a prior $p\in(0,1]$ of the rational type. Then in every Markov perfect equilibrium $(\sigma,\mu)$ of the $\delta$-discounted game, the rational long-run player plays a pure action at every history:
--   $$\forall h,\quad \exists c,\quad \operatorname{supp}\sigma_L(h)=\{c\}.$$
--   Concretely, the rational type plays $0$ at every history whose record contains an action other than $c^*$, and $c^*$ at every other history when $p<1$.
--
--   For $\delta=1$ this is `ReputationExit.lemma_3`, without its connectedness hypothesis, which the argument does not use.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 3 (p. 17; proof in the Appendix) and its discounted use in Appendix B.3 (pp. 41-42)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Lemma 3 (p. 17) at a fixed discount factor `δ ∈ (0,1]` (Appendix B.3, p. 41). -/
theorem lemma_3_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction δ cstar) (hA2 : G.toEnv.StrictIC δ cstar)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    ∀ h : G.toEnv.History, ∃ c, (σ.long h).support = {c} := by sorry

end ReputationExit
