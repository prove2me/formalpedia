-- Prove2me | Theorems.hex_37.hex_d5.Thm_WhitneyEmbedding_countable_chart_representatives
-- name    : WhitneyEmbedding.countable_chart_representatives
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:12.780994+00:00
-- url     : https://prove2.me/theorems/37d52446-334f-51f3-ac73-48353763fe8c
-- title:
--   Countably many Euclidean chart representatives of a smooth map $M\to\mathbb R^N$
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $G:M\to\mathbb R^N$ be smooth.
--
--   Then there are open sets $V_j\subseteq\mathbb R^n$ and maps $g_j:\mathbb R^n\to\mathbb R^N$, smooth on $V_j$ ($j\in\mathbb N$), that represent $G$ at every point. For each $x\in M$ there are $j$ and $a\in V_j$ with
--   $$g_j(a)=G(x)\qquad\text{and}\qquad \operatorname{im} dg_j(a)=\operatorname{im} dG_x\subseteq\mathbb R^N .$$
--
--   One takes $g_j=G\circ\varphi_j^{-1}$ on $V_j=\varphi_j(U_j)$, for a countable family of charts $(U_j,\varphi_j)$ covering $M$. Such a family exists by second countability. Since $d\varphi_j$ is an isomorphism, $dG_x$ and $d(G\circ\varphi_j^{-1})_{\varphi_j(x)}$ have the same image.
--
--   This lemma moves pointwise statements about the tangent images of a smooth map on a manifold to Euclidean coordinate representatives, as in general-position arguments.
--
--   **Formalization note.** Images are compared as subsets of $\mathbb R^N$, using the identification of tangent spaces of $\mathbb R^N$ with $\mathbb R^N$. The family is indexed by $\mathbb N$; for empty $M$ it can be taken with empty $V_j$.
-- source:
--   Standard: a second-countable manifold is covered by countably many charts, and in a chart the differential of a smooth map is computed by its coordinate representative. See J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 1 (countable atlases, Lemma 1.10) and Ch. 3 (computations in coordinates).

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.countable_chart_representatives (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
      (V : ℕ → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, IsOpen (V j)) ∧ (∀ j, ContDiffOn ℝ ∞ (g j) (V j)) ∧
      ∀ x : M, ∃ j, ∃ a ∈ V j, g j a = G x ∧
        Set.range (fderiv ℝ (g j) a) =
          (Set.range (mfderiv (𝓡 n) (𝓡 N) G x) : Set (EuclideanSpace ℝ (Fin N))) := by sorry
