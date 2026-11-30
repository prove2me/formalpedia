-- Prove2me | Theorems.hex_41.hex_85.Thm_FoundationsML_MultiClass_multiclass_vote_sampling_large_margin_tail
-- name    : FoundationsML.MultiClass.multiclass_vote_sampling_large_margin_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:10:00.696552+00:00
-- url     : https://prove2.me/theorems/418543b5-a751-55d2-9480-45ab7e7a0e67
-- title:
--   Sampling a multiclass vote: $\mathrm{margin}(f)>\theta\Rightarrow\Pr_{g\sim Q}[\mathrm{margin}(g)\le\theta/2]\le(k-1)e^{-N\theta^2/8}$
-- statement:
--   This is the multiclass analog of Eq. (7) in the proof of Theorem 6 of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A (*Generalization Error for Multiclass Problems*). It complements `multiclass_vote_sampling_margin_tail`. That result controls examples with nonpositive margin; this one controls examples with margin above $\theta$.
--
--   **Setting.**
--
--   - $\mathcal H$ is a finite set of base classifiers $h:X\times Y\to\{0,1\}$, and $Y$ has $k\ge2$ labels.
--   - $f=\sum_ha_hh$ is a convex combination, with margin (Eq. (13))
--   $$\operatorname{margin}(f,x,y)=f(x,y)-\max_{\ell\ne y}f(x,\ell).$$
--   - $g=\frac1N\sum_{i=1}^Nh_i$, where $h_1,\dots,h_N$ are drawn independently from $Q=(a_h)$.
--
--   **Statement.** Fix $x$ and $y$, and let $\theta>0$ and $N\ge1$. If $\operatorname{margin}(f,x,y)>\theta$, then
--   $$\Pr_{g\sim Q}\Big[\operatorname{margin}(g,x,y)\le\tfrac\theta2\Big]\le(k-1)\,e^{-N\theta^2/8}.$$
--
--   The factor $k-1$ comes from a union bound over the competing labels $y'\ne y$. It is the source of the extra $\log k$ in the multiclass margin bound of Theorem 6, compared with the binary Theorem 1.
--
--   **Formalization Note.** The instance $x$ is fixed. Each base classifier is represented by its label scores $h(\ell)\in\{0,1\}$ on a finite label type with at least two elements, and $k$ is its cardinality. The probability over $g$ is the finite sum over $N$-tuples weighted by $\prod_ia_{h_i}$.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A, proof of Theorem 6, analog of Equation (7) (preprint p. 27)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiclass_vote_sampling_large_margin_tail {J L : Type*} [Fintype J] [Fintype L] [DecidableEq L] [Nontrivial L]
    (N : ℕ) (hN : 0 < N) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∑ j, a j = 1)
    (h : J → L → ℝ) (hh : ∀ j l, h j l = 0 ∨ h j l = 1) (y : L) (θ : ℝ) (hθ : 0 < θ)
    (hf : θ < (∑ j, a j * h j y) - (univ.erase y).sup' univ_nontrivial.erase_nonempty
      (fun l => ∑ j, a j * h j l)) :
    ∑ v : Fin N → J, (∏ i, a (v i)) *
      (if (1 / (N : ℝ)) * ∑ i, h (v i) y - (univ.erase y).sup'
          univ_nontrivial.erase_nonempty (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) l) ≤ θ / 2
        then (1 : ℝ) else 0) ≤ ((Fintype.card L : ℝ) - 1) * Real.exp (-(N * θ ^ 2 / 8)) := by sorry

end FoundationsML.MultiClass
