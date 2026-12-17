-- Prove2me | Theorems.hex_25.hex_cf.Thm_WhitneyEmbedding_dim_one_noncompact_component_interval
-- name    : WhitneyEmbedding.dim_one_noncompact_component_interval
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:37:35.983853+00:00
-- url     : https://prove2.me/theorems/25cfc691-f4f7-5630-b86a-65a4eea30e53
-- title:
--   A noncompact connected component of a smooth $1$-manifold is diffeomorphic to an open interval
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary, and let $C\subseteq M$ be a clopen, connected, noncompact subset (for instance a noncompact connected component of $M$). Then there is a smooth function $\psi:M\to\mathbb R$ such that
--   $$\psi(C)\subseteq(-1,1),$$
--   $\psi|_C:C\to\mathbb R$ is a topological embedding, and $d\psi_y\ne0$ for every $y\in C$.
--
--   This is the noncompact half of the classification of $1$-manifolds: every noncompact connected smooth $1$-manifold without boundary is diffeomorphic to $\mathbb R$, equivalently to the interval $(-1,1)$.
--
--   **Formalization note.** Since $C$ is clopen, it is described through a function defined on all of $M$; no open-submanifold structure is needed. The target $(-1,1)$ is chosen so that the image fits into the unit disc after the inclusion $\mathbb R\hookrightarrow\mathbb R^2$.
-- source:
--   J. Milnor, Topology from the Differentiable Viewpoint, Univ. Press of Virginia 1965, Appendix: Classifying 1-manifolds; D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_noncompact_component_interval
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) (hCk : ¬ IsCompact C) :
    ∃ ψ : M → ℝ,
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ MapsTo ψ C (Ioo (-1) 1) ∧
      IsEmbedding (C.restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y) := by sorry
