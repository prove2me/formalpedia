-- Prove2me | Theorems.hex_2d.hex_27.Thm_SqueezeSense_lemma_6
-- name    : SqueezeSense.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:48.873007+00:00
-- url     : https://prove2.me/theorems/2d27b0c2-756b-5546-815e-93e2e60ba931
-- title:
--   Lemma 6 — reduction via convolution
-- statement:
--   Let $V,W\in\mathbb R^{n\times n}$ be positive semidefinite with $W\ge V$ (i.e. $W-V$ positive semidefinite). There is an algorithm, independent of $m$, that maps a sample $r\sim\mathcal N[m,V]$ to a sample $r'\sim\mathcal N[m,W]$, for every $m\in\mathbb R^n$.
--
--   This lets a lower-bound argument trade a noisier observation for a less noisy one.
--
--   Differences from the source:
--   - reading: an algorithm, independent of m, mapping r ∼ N[m, V] to r′ ∼ N[m, W] → a Markov kernel κ on ℝⁿ (not depending on m) with N[m, V].bind κ = N[m, W] for every m; reason: a randomized algorithm acting on one sample is a Markov kernel
-- source:
--   arXiv:2609.38678v1, Lemma 6, p. 27

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 6 (reduction via convolution): for positive semidefinite `V ≤ W` (Loewner order) there
is a Markov kernel `κ` on `ℝⁿ`, not depending on the mean `m`, that maps a sample of `N[m, V]` to a
sample of `N[m, W]`, for every `m`. -/
theorem lemma_6 {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (hW : W.PosSemidef)
    (hVW : (W - V).PosSemidef) :
    ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ m : EuclideanSpace ℝ (Fin n), (multivariateGaussian m V).bind κ = multivariateGaussian m W := by sorry

end SqueezeSense
