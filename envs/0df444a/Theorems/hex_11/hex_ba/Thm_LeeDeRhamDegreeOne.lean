-- Prove2me | Theorems.hex_11.hex_ba.Thm_LeeDeRhamDegreeOne
-- name    : LeeDeRhamDegreeOne
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:19:08.925479+00:00
-- url     : https://prove2.me/theorems/11bad5b7-5daf-5992-bc6e-aa036899178e
-- title:
--   The degree-one de Rham isomorphism by periods on smooth manifolds
-- statement:
--   Let $M$ be a Hausdorff, sigma-compact smooth manifold without boundary modeled on a finite-dimensional real normed space $E$. Let $Z$ be the space of smooth one-forms with symmetric derivative in local coordinates and $B$ the subspace of global differentials of smooth real functions. The linear period map induces an isomorphism
--   $$ Z/B \simeq \operatorname{Hom}_{\mathbb R}(H_1(M;\mathbb R),\mathbb R). $$
--   The period functional of each form is the restriction to cycles of a cochain locally given by endpoint differences of smooth primitives. Two representatives determine the same class exactly when their difference is exact.
--
--   This is the real degree-one comparison in an explicit continuous path and triangle model of singular homology.
-- source:
--   John M. Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 18, Theorem 18.14, p. 484, https://doi.org/10.1007/978-1-4419-9982-5. Degree-one dual formulation for manifolds without boundary using continuous paths and triangles.

import Definitions.hex_e9.hex_cc.Def_LeeFormsOne
open scoped ContDiff Manifold
open LeeDeRham.Manifold

theorem LeeDeRhamDegreeOne (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    ∃ (Z : Submodule ℝ (Form E M)) (B : Submodule ℝ Z)
      (P : Z →ₗ[ℝ] (HOne M →ₗ[ℝ] ℝ)),
      (∀ a, a ∈ Z ↔ ChartClosed E a) ∧
      (∀ a : Z, a ∈ B ↔ ∃ f : M → ℝ, (∀ x, Smooth E f x) ∧ differential E f = a.val) ∧
      (∀ a : Z, ∃ L : Cochain M, Represents E a.val L ∧ restrict M L = P a) ∧
      Nonempty (Comparison (W := ↥Z) (Y := HOne M →ₗ[ℝ] ℝ) B P) := by sorry
