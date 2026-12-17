-- Prove2me | Theorems.hex_26.hex_7e.Thm_WhitneyEmbedding_dim_one_union_two_arcs
-- name    : WhitneyEmbedding.dim_one_union_two_arcs
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:32:28.950832+00:00
-- url     : https://prove2.me/theorems/267ee7a7-5bc4-53df-b5ca-2645f6bd3608
-- title:
--   Gale's lemma: the union of two overlapping arcs is an arc or a circle
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary. Call an open set $U\subseteq M$ an **arc** if there is a smooth function $\psi:M\to\mathbb R$ with $\psi(U)=(-1,1)$ such that $\psi|_U$ is a topological embedding with $d\psi_y\ne0$ for all $y\in U$ (that is, $U$ is smoothly diffeomorphic to an open interval), and a **circle** if there is a smooth map $\psi:M\to\mathbb R^2$ with $\psi(U)=S^1$ such that $\psi|_U$ is a topological embedding with injective differential on $U$.
--
--   Let $U,V\subseteq M$ be open arcs with $U\cap V\ne\varnothing$. Then
--   $$U\cup V\ \text{is an arc or a circle.}$$
--
--   This is the key lemma in Gale's proof of the classification of $1$-manifolds. It records what can happen when two coordinate intervals overlap: their union is again an interval, or the two intervals close up into a circle.
--
--   **Formalization note.** Arcs and circles are described by maps defined on all of $M$, so no open-submanifold structure is needed.
-- source:
--   D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175; J. Milnor, Topology from the Differentiable Viewpoint, Appendix: Classifying 1-manifolds.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_union_two_arcs
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V)
    (hUa : (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' U = Ioo (-1) 1 ∧
      IsEmbedding ((U).restrict ψ) ∧ ∀ y ∈ U, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)))
    (hVa : (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' V = Ioo (-1) 1 ∧
      IsEmbedding ((V).restrict ψ) ∧ ∀ y ∈ V, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)))
    (hUV : (U ∩ V).Nonempty) :
    (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' (U ∪ V) = Ioo (-1) 1 ∧
      IsEmbedding ((U ∪ V).restrict ψ) ∧ ∀ y ∈ (U ∪ V), Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)) ∨
    (∃ ψ : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧
      ψ '' (U ∪ V) = Metric.sphere 0 1 ∧ IsEmbedding ((U ∪ V).restrict ψ) ∧
      ∀ y ∈ (U ∪ V), Injective (mfderiv (𝓡 1) (𝓡 2) ψ y)) := by sorry
