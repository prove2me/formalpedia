-- Prove2me | Theorems.hex_27.hex_c5.Thm_bernoulli_tangent_sampling_deviation_bound_probability_mono
-- name    : bernoulli_tangent_sampling_deviation_bound_probability_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-13T23:15:13.369675+00:00
-- url     : https://prove2.me/theorems/27c5a315-a331-45b5-943c-f9f7c8c496d6
-- statement:
--   Role. It is a reusable node in the Candes-Recht decomposition, phrased as a standalone theorem so that downstream sketches can import it directly.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For tangent-space nodes, the main event is that the sampled tangent operator is well conditioned; this prevents a nonzero tangent perturbation from agreeing with M on the sampled entries.
--
--   Claim. Monotonicity of Bernoulli probability for tangent deviation-bound events: a smaller deviation threshold implies any larger threshold.
--
--   Lecture-note formulation:
--
--   $$
--   E_{\mathrm{strong}}\subseteq E_{\mathrm{weak}}
--   \quad\Longrightarrow\quad
--   \mathbb P_p(E_{\mathrm{weak}})\ge \mathbb P_p(E_{\mathrm{strong}}).
--   $$
--
--   Decomposition status. A corresponding proof sketch reduces this node to smaller mathematical subclaims. The checked reduction uses 2 subclaims: Bernoulli event probability mono; tangent sampling deviation bound mono.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_47.hex_49.Def_matrix_completion_bernoulli
import Definitions.hex_8d.hex_07.Def_matrix_completion_tangent
open MatrixCompletion

theorem bernoulli_tangent_sampling_deviation_bound_probability_mono
    {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} (S : SVD M r)
    (p small large c β : ℝ) :
    0 ≤ p → p ≤ 1 →
    small ≤ large →
    bernoulliEventProb p
        (fun Omega => TangentSamplingDeviationBound Omega S p small) ≥
        1 - c * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => TangentSamplingDeviationBound Omega S p large) ≥
        1 - c * Real.rpow (↑(max n₁ n₂)) (-β) := by
  sorry
