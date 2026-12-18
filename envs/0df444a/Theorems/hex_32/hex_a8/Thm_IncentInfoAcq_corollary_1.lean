-- Prove2me | Theorems.hex_32.hex_a8.Thm_IncentInfoAcq_corollary_1
-- name    : IncentInfoAcq.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:51.600698+00:00
-- url     : https://prove2.me/theorems/32a8299c-c113-5de5-83b7-55e052d1c726
-- title:
--   Corollary 1 — scaling the noise by $k>1$ weakly raises the optimal cutoff when the cost is convex
-- statement:
--   Suppose the cost function is weakly convex (and, as throughout Appendix A, weakly increasing, with $\varphi_1$ satisfying increasing elasticity above 1). If $\varepsilon_2 = k\varepsilon_1$ with some constant $k > 1$, so that $\varepsilon_2$ has density $x \mapsto \varphi_1(x/k)/k$, then the Theorem 2 cutoffs satisfy $d^*_1 \le d^*_2$.
--
--   Differences from the source:
--   - reading: Corollary 1 states only 'the cost function is weakly convex' → also ϕ1 satisfies increasing elasticity above 1 and c is weakly increasing; reason: the corollary is derived from Proposition 4 (p. 55) in Appendix A, whose standing assumptions these are (p. 35, footnote 25)
--   - encoding: ε2 = kε1 and d*_i → ϕ2 x = ϕ1(x/k)/k and IsDstar ϕi c d_i; reason: the density of kε1; d*_i is the Theorem 2 cutoff for (ϕi, c)
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Corollary 1, Appendix A, p. 35; proof pp. 55–56

import Mathlib
import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff

namespace IncentInfoAcq

/-- **Corollary 1** (arXiv:2410.13978v5, Appendix A, p. 35; proof pp. 55–56). Suppose that the cost
function is weakly convex. If `ε₂ = k ε₁` with some constant `k > 1`, then `d*₁ ≤ d*₂`.

**Formalization Note** `ε₁` has density `ϕ₁` and `ε₂ = kε₁` has density `x ↦ ϕ₁(x/k)/k`; `d*ᵢ` is the
Theorem 2 cutoff for `(ϕᵢ, c)`. The Appendix A context is kept: `ϕ₁` satisfies increasing elasticity
above 1 (Proposition 4) and the cost is weakly increasing (footnote 25), lower semicontinuous, with a
well-posed agent problem for both densities. -/
theorem corollary_1 (ϕ1 : ℝ → ℝ) (hϕ : IsSignalDensity ϕ1) (hIEA : IncreasingElasticityAbove ϕ1 1)
    (k : ℝ) (hk : 1 < k) (c : ℝ → ℝ) (hm : MonotoneOn c (Set.Ici 0))
    (hconv : ConvexOn ℝ (Set.Ici 0) c) (hl : LowerSemicontinuousOn c (Set.Ici 0))
    (hw1 : WellPosed ϕ1 c) (hw2 : WellPosed (fun x => ϕ1 (x / k) / k) c) (d1 d2 : ℝ)
    (h1 : IsDstar ϕ1 c d1) (h2 : IsDstar (fun x => ϕ1 (x / k) / k) c d2) :
    d1 ≤ d2 := by sorry

end IncentInfoAcq
