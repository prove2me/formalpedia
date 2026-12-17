-- Prove2me | Theorems.hex_2d.hex_b1.Thm_WhitneyEmbedding_self_transverse_bad_linear_maps_critical_value_cover
-- name    : WhitneyEmbedding.self_transverse_bad_linear_maps_critical_value_cover
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:11:59.45068+00:00
-- url     : https://prove2.me/theorems/2db11a4e-9bc8-5672-81a5-961d72e5fa25
-- title:
--   Parametric transversality in coordinates: non-transverse $L$ are critical values of countably many maps $\mathcal H\to\mathcal H$
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, let $G:M\to\mathbb R^N$ be a smooth injective map, and let $k\ge 2n$. Put $\mathcal H=\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$. Call $L\in\mathcal H$ **non-transverse** if there are $x\neq y$ with $L(G(x))=L(G(y))$ and
--   $$\operatorname{im} d(L\circ G)_x+\operatorname{im} d(L\circ G)_y\neq\mathbb R^k .$$
--
--   Then there are open sets $U_i\subseteq\mathcal H$ and maps $f_i:\mathcal H\to\mathcal H$ of class $C^1$ on $U_i$ ($i\in\mathbb N$) such that every non-transverse $L$ is a **critical value** of some $f_i$. That is, $L=f_i(z)$ for some $z\in U_i$ at which $df_i(z)$ is not surjective.
--
--   This is the coordinate form of the parametric transversality theorem for the family
--   $$\Phi(x,y,L)=L\bigl(G(x)-G(y)\bigr)$$
--   on $(M\times M\setminus\Delta)\times\mathcal H$. Near a point with $G(x)\neq G(y)$, say with $m$-th coordinate of $G(x)-G(y)$ nonzero, the zero set $\Phi^{-1}(0)$ is a graph over the chart coordinates of $(x,y)$ and the columns of $L$ other than the $m$-th. It therefore has dimension
--   $$2n+k(N-1)\le Nk=\dim\mathcal H .$$
--   A zero $(x,y,L)$ is a critical point of the projection $\Phi^{-1}(0)\to\mathcal H$ exactly when $\Phi(\cdot,\cdot,L)$ fails to be transverse to $0$ at $(x,y)$. The hypothesis $k\ge2n$ makes the parameter dimension at most $\dim\mathcal H$, so the parametrizations can be taken with domain $\mathcal H$ (padding with dummy coordinates when $k>2n$).
--
--   **Formalization note.** Using $\mathcal H$ itself as the domain means that only the equidimensional Sard theorem is needed downstream.
-- source:
--   Proof of the parametric transversality theorem: V. Guillemin and A. Pollack, Differential Topology, Prentice-Hall 1974, Ch. 2 §3 (The Transversality Theorem and its proof via Sard's theorem applied to the projection S -> parameter space); J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 6 (Parametric Transversality Theorem). Applied to F(x,y,L)=L(G(x)-G(y)) on (M x M minus the diagonal) x Hom(R^N,R^k), as in the general-position step of H. Whitney, Ann. of Math. 45 (1944), pp. 220-246.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.self_transverse_bad_linear_maps_critical_value_cover (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) (hGi : Injective G) (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))) (U : ℕ → Set (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ L : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (∃ x y, x ≠ y ∧ (L ∘ G) x = (L ∘ G) y ∧
          Submodule.span ℝ
          ((Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x) ∪
            Set.range (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) y) :
              Set (EuclideanSpace ℝ (Fin k)))) ≠ ⊤) →
        ∃ i, ∃ z ∈ U i, ¬ Surjective (fderiv ℝ (f i) z) ∧ f i z = L := by sorry
