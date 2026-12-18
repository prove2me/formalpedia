-- Prove2me | Theorems.hex_16.hex_46.Thm_LeeDeRhamDegreeZero
-- name    : LeeDeRhamDegreeZero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:18:11.960649+00:00
-- url     : https://prove2.me/theorems/164647d0-da6e-5495-bfda-b30253777c49
-- title:
--   The degree-zero de Rham isomorphism by point evaluation
-- statement:
--   Let $M$ be a topological space charted on a real normed space $E$. Write $Z^0$ for the real functions smooth in the preferred charts with zero derivative there. Evaluation on point classes gives a real linear isomorphism
--   $$ Z^0 \simeq \operatorname{Hom}_{\mathbb R}(H_0(M;\mathbb R),\mathbb R),\qquad f\mapsto([x]\mapsto f(x)). $$
--   This is the degree-zero comparison in the dual formulation. The local coordinate hypotheses suffice even without chart compatibility.
-- source:
--   John M. Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 18, Theorem 18.14, p. 484, https://doi.org/10.1007/978-1-4419-9982-5. Degree-zero dual formulation extended to charted spaces.

import Definitions.hex_61.hex_9e.Def_LeeFormsZero
open LeeDeRham

theorem LeeDeRhamDegreeZero (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    ∃ (Z : Submodule ℝ (M → ℝ)) (P : Z ≃ₗ[ℝ] (H0 M →ₗ[ℝ] ℝ)),
      (∀ f, f ∈ Z ↔ ClosedZero E f) ∧ ∀ (f : Z) (x : M), P f (point M x) = f.val x := by sorry
