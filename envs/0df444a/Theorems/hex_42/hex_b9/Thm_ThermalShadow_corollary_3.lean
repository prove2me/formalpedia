-- Prove2me | Theorems.hex_42.hex_b9.Thm_ThermalShadow_corollary_3
-- name    : ThermalShadow.corollary_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:39.758822+00:00
-- url     : https://prove2.me/theorems/42b9e555-45e4-53c8-8f0a-7d4258ce0fb1
-- title:
--   Corollary 3 (corrected: m ≥ 2) — learning $p'=(k_i/K)$ from samples of a random subset to TV $\varepsilon$ needs $\Omega((m+\log(1/\delta))/\varepsilon^2)$ samples
-- statement:
--   There are absolute constants $C_0,c_0>0$ such that the following holds. Let $\varepsilon,\delta\in(0,1/8]$ and $m\ge2$. Let $K\ge C_0(m^2+\log^2(1/\delta))/(\varepsilon^4\delta)$ and $n\ge\log_2(mK)$, and partition $\{0,1\}^n$ into $m$ bins whose sizes differ by at most $1$. Suppose an algorithm, possibly randomized, sees $S$ i.i.d. uniform samples from the elements of $I$, a uniformly random $K$-subset with $|I\cap B_i|=k_i$. Suppose that for every distribution $p'=(k_1/K,\dots,k_m/K)$ it outputs $q$ with $d_{TV}(q,p')\le\varepsilon$ with probability at least $1-\delta$. Then $S\ge c_0(m+\log(1/\delta))/\varepsilon^2$.
--
--   Differences from the source:
--   - correction: m ≥ 1 (unrestricted) → m ≥ 2; reason: at m = 1 the only distribution p' = (1) is output with 0 samples, so S ≥ c₀ log(1/δ)/ε² > 0 fails; Theorem 2's proof uses m = ⌊log₂(M+1)+1⌋ ≥ 2; excluded cases: m = 1
--   - reading: K = Ω((m² + log²(1/δ))/(ε⁴δ)) and Ω((m + log(1/δ))/ε²) → K ≥ C₀(m² + log²(1/δ))/(ε⁴δ) and S ≥ c₀(m + log(1/δ))/ε² with absolute C₀, c₀ quantified first; reason: Ω as uniform constants
--   - generalization: estimates q ∈ [0,1]^m → estimates in ℝ^m; reason: clipping to [0,1]^m never increases the distance to p', so the bound is the same
--   - encoding: ε, δ ≤ 1/8 → 0 < ε ≤ 1/8 and 0 < δ ≤ 1/8; reason: accuracy and probability parameters are positive
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Corollary 3, p. 21

import Mathlib
import Definitions.hex_a7.hex_6e.Def_ThermalShadow_SubsetSampling

/-!
# Corollary 3 — learning a rational distribution from samples of a random subset

Chen, Gilyén, arXiv:2603.16845v2, Corollary 3, p. 21.

**Constants.** There are absolute constants `C₀, c₀ > 0` (the `Ω`'s of the statement).

**Parameters.**
* `ε, δ ∈ (0, 1/8]` and `m ≥ 2`.
* `K ≥ C₀ (m² + log²(1/δ))/(ε⁴ δ)` and `n ≥ log₂(mK)`.
* `{0,1}^n` is partitioned into `m` bins whose sizes differ by at most `1`.

**Unknown distribution.** `p' = (k_1/K, …, k_m/K)` is any distribution with these rational
probabilities. `I` is a uniformly random `K`-subset of `{0,1}^n` with `|I ∩ B_i| = k_i`.

**Conclusion.** Let an algorithm, possibly randomized, see `S` i.i.d. uniform samples from the
elements of `I`. Suppose that, for every such `p'`, it outputs `q` within total variation distance
`ε` of `p'` with probability at least `1 − δ`. Then `S ≥ c₀ (m + log(1/δ))/ε²`.

The outputs `q` are allowed to be any vectors in `ℝ^m` (the paper has `[0,1]^m`). Clipping to
`[0,1]^m` does not increase the distance to `p'`, so this is the same bound.
-/

namespace ThermalShadow

open MeasureTheory

/-- **Corollary 3** (arXiv:2603.16845v2, p. 21; corrected: `m ≥ 2`). -/
theorem corollary_3 :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (ε δ : ℝ) (m K n : ℕ) (bin : (Fin n → Bool) → Fin m),
      0 < ε → ε ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 2 ≤ m →
      C₀ * ((m : ℝ) ^ 2 + Real.log (1 / δ) ^ 2) / (ε ^ 4 * δ) ≤ K →
      Real.logb 2 ((m : ℝ) * K) ≤ n → IsBalancedBins bin →
      ∀ (S : ℕ) (alg : (Fin S → (Fin n → Bool)) → Measure (Fin m → ℝ)),
        (∀ y, IsProbabilityMeasure (alg y)) →
        (∀ cnt : Fin m → ℕ, ∑ i, cnt i = K →
          1 - δ ≤ algSuccess (subsetProb K bin cnt) alg
            {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε}) →
        c₀ * ((m : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ S := by sorry

end ThermalShadow
