-- Prove2me | Theorems.hex_29.hex_ed.Thm_ExplainInfoDesign_claim_C_1
-- name    : ExplainInfoDesign.claim_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:19.667925+00:00
-- url     : https://prove2.me/theorems/29ed94e1-c2a7-5861-ac4d-e52e55557cf6
-- title:
--   Claim C.1 — a convex-partitional signal inducing µ_i is sent only at x_i and x_0, with equal probabilities
-- statement:
--   **Claim C.1.** In the instance of Section 4.1.2, let $s_\ell$ be a signal of a convex-partitional policy $\pi^{\mathrm{convex}}$ (any number of parts), sent with positive probability, and let $\alpha_k:=\pi^{\mathrm{convex}}(s_\ell\mid x_k)$ for $k=0,1,\dots,m+1$. If $s_\ell$ induces $\mu_i$, then $s_\ell$ is sent only at $x_i$ and $x_0$ ($\alpha_j=0$ for every $j\in[m+1]\setminus\{i\}$), and moreover $\alpha_i=\alpha_0$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: x_1, …, x_{m+1} and the masses of Section 4.1.2 → points indexed by Fin (m+1); the prior Σ_i (1/(m+1) − ε) δ_{x_i} + (m+1)ε δ_{x_0}; reason: 0-based indexing; the same instance
--   - reading: K convex subsets with non-overlapping interiors, revealing which subset contains the state → at most K convex parts covering [0,1]^m with pairwise disjoint interiors; states in the interior of a part get its signal, boundary states may randomize among the parts containing them; reason: Figure 3b allows randomization on partition boundaries; under a continuous prior the boundaries are null (footnote 6)
--   - encoding: a signal s_ℓ that induces μ_i → a signal of positive probability whose posterior mean is μ_i; reason: a signal of probability 0 induces no posterior
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Claim C.1 (proof of Lemma 4.5), p. 34 (PDF 35)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Definitions.hex_30.hex_a4.Def_ExplainInfoDesign_TightInstance
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Claim C.1** (proof of Lemma 4.5; arXiv:2508.14196v4, p. 34). In the instance of Section 4.1.2,
let `s_ℓ` be a signal of a convex-partitional policy, sent with positive probability, that
induces the posterior mean `μ_i`, and let `α_k = π^convex(s_ℓ | x_k)`. Then `s_ℓ` is sent only at
`x_i` and `x_0` (`α_j = 0` for every `j ∈ [m+1]`, `j ≠ i`), and moreover `α_i = α_0`. -/
theorem claim_C_1 (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / ((m : ℝ) + 1)) (x : Fin (m + 1) → (Fin m → ℝ)) (hx : AffineIndependent ℝ x)
    (hxc : ∀ i, x i ∈ cube m) (K : ℕ) (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) (s : Fin K)
    (hs : 0 < sigProb (tightPrior m ε x) π s) (i : Fin (m + 1))
    (hi : postMean (tightPrior m ε x) π s = tightMean m ε x i) :
    (∀ j, j ≠ i → π.sig s (x j) = 0) ∧ π.sig s (x i) = π.sig s (tightCenter x) := by sorry

end ExplainInfoDesign
