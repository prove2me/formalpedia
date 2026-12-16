-- Prove2me | Theorems.hex_41.hex_12.Thm_WhitneyEmbedding_exists_properly_projectable_immersion
-- name    : WhitneyEmbedding.exists_properly_projectable_immersion
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:23:51.643819+00:00
-- url     : https://prove2.me/theorems/4112068a-e8ab-5409-b96d-a64996346adf
-- title:
--   Paraboloid lift: a smooth injective immersion that stays proper under every projection not killing a fixed direction
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, and let $e:M\to\mathbb R^{2n+1}$ be a smooth closed embedding whose differential $de_x$ is injective at every point.
--
--   Then there exist a dimension $N$, a smooth map $G:M\to\mathbb R^N$ and a nonzero vector $v\in\mathbb R^N$ with the following properties.
--
--   1. $G$ is injective and an immersion: $dG_x$ is injective for all $x\in M$.
--   2. For every $k$ and every linear map $L:\mathbb R^N\to\mathbb R^k$,
--   $$L(v)\neq 0\quad\Longrightarrow\quad L\circ G:M\to\mathbb R^k\ \text{is proper}.$$
--
--   This is the properness device used in the classical proof of the Whitney embedding theorem for non-compact manifolds. A typical witness is the paraboloid lift $G(x)=(e(x),\lVert e(x)\rVert^2)$ with $v$ the last basis vector. After this lift, properness survives every linear projection that does not kill $v$. So a general-position argument for projections to $\mathbb R^{2n}$ only has to handle immersivity and self-transversality, together with the open condition $L(v)\ne 0$.
--
--   **Formalization note.** Properness is `IsProperMap`, which in Lean includes continuity. The conclusion quantifies over all target dimensions $k$.
-- source:
--   J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Springer 2013, Chapter 6, proof of the Whitney Embedding Theorem (Thm 6.15): a bounded injective immersion F is augmented by a proper exhaustion function rho to G=(F,rho), and projections along directions not lying in the horizontal hyperplane remain proper. Here the same device is realized by the paraboloid lift G(x)=(e(x),|e(x)|^2) of a closed embedding e.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.exists_properly_projectable_immersion (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (e : M → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (he : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ e) (hei : IsClosedEmbedding e)
    (hed : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) e x)) :
    ∃ (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)),
      ContMDiff (𝓡 n) (𝓡 N) ∞ G ∧ Injective G ∧
      (∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x)) ∧ v ≠ 0 ∧
      ∀ (k : ℕ) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        L v ≠ 0 → IsProperMap (L ∘ G) := by sorry
