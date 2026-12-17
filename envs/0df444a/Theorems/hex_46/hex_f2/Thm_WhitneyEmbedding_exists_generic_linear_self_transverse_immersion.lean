-- Prove2me | Theorems.hex_46.hex_f2.Thm_WhitneyEmbedding_exists_generic_linear_self_transverse_immersion
-- name    : WhitneyEmbedding.exists_generic_linear_self_transverse_immersion
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:23:51.537966+00:00
-- url     : https://prove2.me/theorems/46f25c0c-a9fc-5bdc-9f60-0db2c20aa38f
-- title:
--   General position for linear projections: a generic $L:\mathbb R^N\to\mathbb R^{2n}$ makes $L\circ G$ a self-transverse immersion
-- statement:
--   Let $n\ge 1$ and let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary. Let $G:M\to\mathbb R^N$ be a smooth injective immersion and let $v\in\mathbb R^N$ be nonzero.
--
--   Then there is a linear map $L:\mathbb R^N\to\mathbb R^{2n}$ such that
--
--   1. $L(v)\neq 0$;
--   2. $f=L\circ G$ is an immersion: $df_x=L\circ dG_x$ is injective for every $x\in M$;
--   3. $f$ is self-transverse: whenever $x\neq y$ and $f(x)=f(y)$,
--   $$\operatorname{im}(df_x)+\operatorname{im}(df_y)=\mathbb R^{2n}.$$
--
--   This is the general-position step of Whitney's proof of the strong embedding theorem. Classically, Lebesgue-almost every linear map $L$ has all three properties: a dimension count handles immersivity, and the parametric transversality theorem (Sard's theorem) handles the double points. Combined with a properness device for the lift $G$, it gives a proper self-transverse immersion $M\to\mathbb R^{2n}$.
--
--   **Formalization note.** Transversality at a double point is stated as: the linear span of the union of the ranges of the two differentials is the whole space. Only the existence of one good $L$ is asserted, together with $L(v)\neq0$, which is what downstream properness arguments need.
-- source:
--   H. Whitney, The self-intersections of a smooth n-manifold in 2n-space, Ann. of Math. 45 (1944), pp. 220-246 (general position step). See also V. Guillemin and A. Pollack, Differential Topology, Prentice-Hall 1974, Ch. 2 §3 (Transversality Theorem, parametric form) and J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 6 (generic projections preserving injective immersions, used for the Whitney theorems). Here the parameter space is the space of linear maps R^N -> R^{2n}.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.exists_generic_linear_self_transverse_immersion (n : ℕ) (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (v : EuclideanSpace ℝ (Fin N)) (hv : v ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      L v ≠ 0 ∧
      (∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) x)) ∧
      (∀ x y, x ≠ y → (L ∘ G) x = (L ∘ G) y →
        Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 (2 * n)) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin (2 * n))))) = ⊤) := by sorry
