-- Prove2me | Theorems.hex_20.hex_c3.Thm_ReputationExit_lemma_3_nash_graph_compact
-- name    : ReputationExit.lemma_3_nash_graph_compact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:09:58.211181+00:00
-- url     : https://prove2.me/theorems/20c348f9-561e-5035-b075-c360b5397551
-- title:
--   Lemma 3 proof: the graph of $\beta\mapsto N(\beta c^*)$ is compact
-- statement:
--   This is the compactness fact invoked in the first preliminary remark of the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 30): "by compactness of the graph of $N$ and upper hemicontinuity, one has that $V_*(\eta)\to V_*$ as $\eta\to0$."
--
--   Let $G$ be a stage game satisfying the standing assumptions of the model, with nonempty action sets:
--
--   - the short-run action spaces are compact metrizable;
--   - $u$, $v$ and $f$ are continuous;
--   - $v\ge0$ is bounded;
--   - $0<f\le1-\xi$.
--
--   Mixed profiles carry the weak topology, under which the space $\Delta(A)$ of mixed profiles is compact. Let $c^*\neq0$ be a commitment action, and for $\beta\in[0,1]$ let $\beta c^*$ be the lottery playing $c^*$ with probability $\beta$ and $0$ otherwise.
--
--   Then the graph of the short-run Nash correspondence along the commitment segment,
--   $$\mathcal S=\{(\beta,\alpha)\in[0,1]\times\Delta(A):\ \alpha\in N(\beta c^*)\},$$
--   is compact.
--
--   Compactness of $\mathcal S$ is the source of every uniformity in the proof of Lemma 3: the uniform incentive margin and the convergence $V_*(\eta)\to V_*$ are both obtained by optimizing continuous functions over $\mathcal S$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, p. 30 (first preliminary remark)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 30: "by compactness of the graph of N". -/
theorem lemma_3_nash_graph_compact {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)]
    (G : StageGame n A Y) (hG : G.Standing) (cstar : G.toEnv.C)
    (hcs : cstar ≠ G.toEnv.zero) :
    IsCompact {z : ℝ × MixedProfile A |
      z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ G.toEnv.resp (G.toEnv.binary z.1 cstar)} := by sorry

end ReputationExit
