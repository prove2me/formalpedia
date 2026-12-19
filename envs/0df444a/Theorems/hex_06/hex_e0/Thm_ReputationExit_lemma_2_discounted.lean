-- Prove2me | Theorems.hex_06.hex_e0.Thm_ReputationExit_lemma_2_discounted
-- name    : ReputationExit.lemma_2_discounted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:48:28.935978+00:00
-- url     : https://prove2.me/theorems/06e0cd46-f6a4-540f-b3fb-49cd8e4f67ab
-- title:
--   Lemma 2 at fixed $\delta$: Markov-perfect long-run play is supported on $\{0,c^*\}$
-- statement:
--   This is **Lemma 2** (zero-or-commitment support) of Luo, *Reputation in the Shadow of Exit*, at an arbitrary fixed discount factor $\delta\in(0,1]$, as used for the discounted game in Appendix B.3.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. Fix $\delta\in(0,1]$, a commitment action $c^*\neq0$, and a prior $p\in(0,1]$ of the rational type. Then in every Markov perfect equilibrium $(\sigma,\mu)$ of the $\delta$-discounted game, the rational long-run player only ever plays $0$ or $c^*$:
--   $$\operatorname{supp}\sigma_L(h)\subseteq\{0,c^*\}\qquad\text{for every history } h.$$
--
--   For $\delta=1$ this is `ReputationExit.lemma_2_v2`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 2 (p. 17; proof in the Appendix) and Appendix B.3 (pp. 41-42)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Lemma 2 (p. 17) at a fixed discount factor `δ ∈ (0,1]` (Appendix B.3, p. 41). -/
theorem lemma_2_discounted {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (cstar : G.toEnv.C) (hc0 : cstar ≠ G.toEnv.zero)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsMarkovPerfect cstar δ p σ μ) :
    ∀ h : G.toEnv.History, (σ.long h).support ⊆ {G.toEnv.zero, cstar} := by sorry

end ReputationExit
