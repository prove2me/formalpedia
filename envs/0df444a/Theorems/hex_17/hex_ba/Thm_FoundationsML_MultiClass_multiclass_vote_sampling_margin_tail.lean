-- Prove2me | Theorems.hex_17.hex_ba.Thm_FoundationsML_MultiClass_multiclass_vote_sampling_margin_tail
-- name    : FoundationsML.MultiClass.multiclass_vote_sampling_margin_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:18.655708+00:00
-- url     : https://prove2.me/theorems/17ba2d85-34a1-4cb3-87ee-958f9309a7e8
-- title:
--   Sampling a multiclass vote: $\mathrm{margin}(f)\le0\Rightarrow\Pr_{g\sim Q}[\mathrm{margin}(g)>\theta/2]\le e^{-N\theta^2/8}$
-- statement:
--   This is the sampling step in the proof of the multiclass margin bound, Theorem 6 of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A (*Generalization Error for Multiclass Problems*). It is the multiclass counterpart of the approximation argument behind Theorem 1. The margin theory of Chapter 9 of Mohri, Rostamizadeh and Talwalkar descends from it.
--
--   **Setting.**
--
--   - $\mathcal H$ is a finite set of base classifiers, viewed as maps $h:X\times Y\to\{0,1\}$; $h(x,\ell)=1$ means that $\ell$ is a plausible label for $x$.
--   - A convex combination $f=\sum_ha_hh$, with $a_h\ge0$ and $\sum_ha_h=1$, has multiclass margin at a labeled example $(x,y)$ (Eq. (13))
--   $$\operatorname{margin}(f,x,y)=f(x,y)-\max_{\ell\ne y}f(x,\ell).$$
--   - Draw $h_1,\dots,h_N$ independently from the distribution $Q=(a_h)$, and let $g=\frac1N\sum_{i=1}^Nh_i\in\mathcal C_N$.
--
--   **Statement.** Fix $x$ and $y$, and let $\theta>0$ and $N\ge1$. If $\operatorname{margin}(f,x,y)\le0$, then
--   $$\Pr_{g\sim Q}\Big[\operatorname{margin}(g,x,y)>\tfrac\theta2\Big]\le e^{-N\theta^2/8}.$$
--
--   In the proof of Theorem 6, this bounds the conditional term
--   $$\mathbf E_{\mathcal D}\big[\Pr_{g\sim Q}[\operatorname{margin}(g,x,y)>\theta/2\mid\operatorname{margin}(f,x,y)\le0]\big].$$
--   This term is the error made by replacing a voting classifier by a random average of $N$ of its base classifiers.
--
--   **Formalization Note.** The instance $x$ is fixed, so each base classifier is represented by its label scores $h(\ell)\in\{0,1\}$ for $\ell$ in a finite label type with at least two elements. The probability over $g$ is the finite sum over all $N$-tuples $(h_1,\dots,h_N)$, weighted by $\prod_ia_{h_i}$.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A (Generalization Error for Multiclass Problems), Eq. (13) and the proof of Theorem 6 (Chernoff step, preprint p. 26)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiclass_vote_sampling_margin_tail {J L : Type*} [Fintype J] [Fintype L] [DecidableEq L] [Nontrivial L]
    (N : ℕ) (hN : 0 < N) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∑ j, a j = 1)
    (h : J → L → ℝ) (hh : ∀ j l, h j l = 0 ∨ h j l = 1) (y : L) (θ : ℝ) (hθ : 0 < θ)
    (hf : (∑ j, a j * h j y) - (univ.erase y).sup' univ_nontrivial.erase_nonempty
      (fun l => ∑ j, a j * h j l) ≤ 0) :
    ∑ v : Fin N → J, (∏ i, a (v i)) *
      (if θ / 2 < (1 / (N : ℝ)) * ∑ i, h (v i) y - (univ.erase y).sup'
          univ_nontrivial.erase_nonempty (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) l)
        then (1 : ℝ) else 0) ≤ Real.exp (-(N * θ ^ 2 / 8)) := by sorry

end FoundationsML.MultiClass
