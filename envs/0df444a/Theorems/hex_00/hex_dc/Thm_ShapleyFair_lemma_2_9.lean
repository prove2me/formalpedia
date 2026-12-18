-- Prove2me | Theorems.hex_00.hex_dc.Thm_ShapleyFair_lemma_2_9
-- name    : ShapleyFair.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:22.586363+00:00
-- url     : https://prove2.me/theorems/00dc8c46-d5ef-55ba-9675-a45df9d917ee
-- title:
--   Lemma 2.9 — SVF implies WPROP with positive Shapley weights
-- statement:
--   For $n\ge1$, if group-welfare maxima are attained and every Shapley value is strictly positive, every $\alpha$-SVF allocation is $\alpha$-WPROP for the weight vector $w_i=\phi_i$.
--
--   Differences from the source:
--   - encoding: w_i = ϕ_i, with Definition 2.8 defining α-WPROP only for weight vectors with every w_i > 0 → ϕ_i > 0 for every agent; reason: a nondegeneracy condition that only excludes instances where the weight vector ϕ is not a weight vector in the sense of Definition 2.8, so the claim is undefined there.
--   - reading: equation (1) writes f(S, y) as a maximum; Section 2 imposes no continuity → HasGroupWelfareMaxima: the defining supremum is attained for every nonempty S and every y in [0,1]^m; reason: the printed max presupposes attainment; continuous valuations (Section 3) satisfy it.
-- source:
--   arXiv:2606.16743v1, Lemma 2.9, p. 8

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

namespace ShapleyFair

/-- Lemma 2.9 with the positivity required by Definition 2.8's weight vector. -/
theorem lemma_2_9 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : I.Valid) (hmax : HasGroupWelfareMaxima I) (hφ : ∀ i, 0 < shapleyValue I i)
    (α : ℝ) (x : Allocation n m) (hsvf : IsSVF I α x) :
    IsWPROP I (shapleyValue I) α x := by sorry

end ShapleyFair
