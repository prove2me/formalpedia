-- Prove2me | Theorems.hex_3e.hex_3f.Thm_HilbertEmbedding_gaussian_feature_l2
-- name    : HilbertEmbedding.gaussian_feature_l2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:21:48.357133+00:00
-- url     : https://prove2.me/theorems/3e3f9444-7a49-49cc-9d5a-dfd0d69cdec4
-- title:
--   Gaussian kernel feature map on $\ell_2$
-- statement:
--   There is a map $G:\ell_2\to\ell_2$ such that for all $u,v\in\ell_2$
--   $$\langle G(u),G(v)\rangle=\exp\Big(-\frac{\|u-v\|^2}{2}\Big).$$
--   In particular $\|G(u)\|=1$ and $\|G(u)-G(v)\|^2=2\big(1-e^{-\|u-v\|^2/2}\big)$, which is comparable to $\min\{\|u-v\|^2,1\}$.
--
--   The Gaussian kernel is positive definite on every Hilbert space (Schoenberg); a concrete feature map is given by the symmetric Fock space, $e^{\langle u,v\rangle}=\sum_n\langle u^{\otimes n},v^{\otimes n}\rangle/n!$. This dimension-free truncation of the Euclidean metric is the ingredient used here to build the collapse map of Corollary 2.2 (the source cites [BMMM21, Cor. 14] for it without proof).
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Lemma 2.1 and Corollary 2.2, p. 5 (auxiliary construction for the two-sided Kirszbraun collapse)

import Mathlib

set_option autoImplicit false

namespace HilbertEmbedding

/-- A feature map for the Gaussian kernel on `ℓ²(ℕ)` with values in `ℓ²(ℕ)`. -/
theorem gaussian_feature_l2 : ∃ G : lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2,
    ∀ u v, @inner ℝ _ _ (G u) (G v) = Real.exp (-(‖u - v‖ ^ 2) / 2) := by sorry

end HilbertEmbedding
