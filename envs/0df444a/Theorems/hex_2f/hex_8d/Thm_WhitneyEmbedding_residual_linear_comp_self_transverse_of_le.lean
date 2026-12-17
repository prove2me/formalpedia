-- Prove2me | Theorems.hex_2f.hex_8d.Thm_WhitneyEmbedding_residual_linear_comp_self_transverse_of_le
-- name    : WhitneyEmbedding.residual_linear_comp_self_transverse_of_le
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:12:21.899463+00:00
-- url     : https://prove2.me/theorems/2f8d109f-9573-5d45-a6a6-15aac002b076
-- title:
--   For $k\ge 2n$, generic linear maps $L:\mathbb R^N\to\mathbb R^k$ make the double points of $L\circ G$ transverse
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, let $G:M\to\mathbb R^N$ be a smooth injective map, and let $k\ge 2n$.
--
--   Then for a **residual** set of linear maps $L\in\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$, the map $f=L\circ G$ is self-transverse: whenever $x\ne y$ and $f(x)=f(y)$,
--   $$\operatorname{im}(df_x)+\operatorname{im}(df_y)=\mathbb R^k .$$
--
--   For $k=2n$ this says that the double points of a generic projection are transverse, which is the case needed for the strong Whitney embedding theorem. For $k>2n$ it says that a generic projection is injective. This is the special case $k\ge2n$ of the more general statement [for all $k$](p2m:theorem/ff13b7ec-9629-5711-866e-a1ecc88cc339). In this range the parameter count makes the equidimensional Sard theorem sufficient.
--
--   **Formalization note.** Transversality is stated as: the span of the union of the two ranges is the whole space. Genericity is expressed with Mathlib's filter `residual`.
-- source:
--   Parametric transversality theorem (V. Guillemin and A. Pollack, Differential Topology, Ch. 2 §3; J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 6) applied to F(x,y,L)=L(G(x)-G(y)), in the range k >= 2n used by the general-position step of H. Whitney, The self-intersections of a smooth n-manifold in 2n-space, Ann. of Math. 45 (1944), pp. 220-246.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.residual_linear_comp_self_transverse_of_le (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G) (k : ℕ) (hk : 2 * n ≤ k) :
    ∀ᶠ (L : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))) in residual (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ∀ x y, x ≠ y → (L ∘ G) x = (L ∘ G) y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin k)))) = ⊤ := by sorry
