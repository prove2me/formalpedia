-- Prove2me | Theorems.hex_32.hex_42.Thm_WhitneyEmbedding_residual_compl_iUnion_image_of_finrank_lt
-- name    : WhitneyEmbedding.residual_compl_iUnion_image_of_finrank_lt
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:47:10.337992+00:00
-- url     : https://prove2.me/theorems/324228c9-42ac-5e84-aabb-602041bc0876
-- title:
--   Countably many $C^1$ images of compact sets of lower dimension form a meagre set
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces with $\dim E<\dim F$. For $i\in\mathbb N$ let $U_i\subseteq E$ be convex, let $K_i\subseteq U_i$ be compact, and let $f_i:E\to F$ be of class $C^1$ on $U_i$.
--
--   Then the union $\bigcup_i f_i(K_i)$ is **meagre** in $F$. Equivalently, its complement is residual:
--   $$\text{for residually many } y\in F:\qquad y\notin f_i(K_i)\ \text{ for every } i\in\mathbb N .$$
--
--   Each $f_i(K_i)$ is compact, hence closed, and it has empty interior because a $C^1$ image of a set of Hausdorff dimension $<\dim F$ has dense complement (the easy case of Sard's theorem). So the union is a countable union of closed nowhere dense sets. This is the Baire-category form of the easy case of Sard's theorem used in general-position arguments.
--
--   **Formalization note.** Genericity is expressed with Mathlib's filter `residual`.
-- source:
--   Easy case of Sard's theorem (images of lower-dimensional sets), as used for Whitney-type general position: J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 6 (Sard's theorem, the case dim M < dim N); combined with the Baire category theorem. In Mathlib the density statement is ContDiffOn.dense_compl_image_of_dimH_lt_finrank.

import Mathlib
open Function Filter Module Set Topology

theorem WhitneyEmbedding.residual_compl_iUnion_image_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : finrank ℝ E < finrank ℝ F)
    (f : ℕ → E → F) (U K : ℕ → Set E)
    (hU : ∀ i, Convex ℝ (U i)) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i)) :
    ∀ᶠ y in residual F, ∀ i, y ∉ f i '' K i := by sorry
