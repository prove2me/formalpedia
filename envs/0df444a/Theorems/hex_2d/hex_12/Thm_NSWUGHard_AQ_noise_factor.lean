-- Prove2me | Theorems.hex_2d.hex_12.Thm_NSWUGHard_AQ_noise_factor
-- name    : NSWUGHard.AQ.noise_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:14:11.873422+00:00
-- url     : https://prove2.me/theorems/2d1216a7-8655-5e2c-9740-2f18efba153c
-- title:
--   Noise factorization of a pairwise independent law bounded below
-- statement:
--   Let $q\ge0$, $k\ge2$, and let $\mu$ be a function on $\{0,\dots,q\}^k$ with $\mu(w)\ge\alpha>0$ for every $w$ which is pairwise uniform: for all distinct coordinates $j_1\neq j_2$ and all $s,t$, the two-dimensional marginal satisfies $\sum_{w:\,w_{j_1}=s,\,w_{j_2}=t}\mu(w)=\frac1{(q+1)^2}$ (so $\mu$ is a balanced, pairwise independent probability distribution). Then there are $\gamma\in(0,1)$ and a pairwise uniform probability distribution $\nu\ge0$ on $\{0,\dots,q\}^k$ such that, for every $R$ and all $F_1,\dots,F_k:\{0,\dots,q\}^R\to\mathbb R$,
--
--   $$\mathbb E_{x\sim\mu^{\otimes R}}\Big[\prod_{j=1}^kF_j(x^j)\Big]=\mathbb E_{y\sim\nu^{\otimes R}}\Big[\prod_{j=1}^k(T_{1-\gamma}F_j)(y^j)\Big],$$
--
--   where in both expectations the columns $(x^1_i,\dots,x^k_i)$, $i\in[R]$, are independent with the indicated law, and $T_{1-\gamma}$ is the noise operator that keeps each coordinate with probability $1-\gamma$ and re-randomizes it uniformly otherwise. In words, $\mu$ is $\nu$ with independent noise on every coordinate.
--
--   This is the correlation-reduction step in the proof of Theorem 2.6 (Mossel) for distributions satisfying hypotheses (a) and (b) of that theorem.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6 (hypotheses (a),(b)), p. 9; Mossel, Gaussian bounds for noise correlation of functions, GAFA 2010, Theorem 6.6

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Noise factorization: a pairwise uniform law `μ` on `[q]_0^k` bounded below by `α > 0` is a
pairwise uniform law `ν` with independent `γ`-noise applied to every coordinate. -/
theorem noise_factor (q k : ℕ) (hk : 2 ≤ k) (μ : (Fin k → Fin (q + 1)) → ℝ) (α : ℝ) (hα : 0 < α)
    (hμα : ∀ w, α ≤ μ w)
    (hμp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), μ w =
        1 / ((q : ℝ) + 1) ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ ν : (Fin k → Fin (q + 1)) → ℝ, (∀ w, 0 ≤ ν w) ∧ ∑ w, ν w = 1 ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), ν w =
          1 / ((q : ℝ) + 1) ^ 2) ∧
      ∀ (R : ℕ) (F : Fin k → Cube q R → ℝ),
        ∑ x : Fin k → Fin R → Fin (q + 1), (∏ i : Fin R, μ (fun j => x j i)) * ∏ j : Fin k, F j (x j) =
          ∑ W : Fin R → Fin k → Fin (q + 1),
            (∏ i : Fin R, ν (W i)) * ∏ j : Fin k, MS.noiseSmooth γ (F j) (fun i => W i j) := by sorry

end NSWUGHard.AQ
