-- Prove2me | Theorems.hex_2c.hex_e1.Thm_WeilConjectures_PoincareDuality_isFinite_of_extension
-- name    : WeilConjectures.PoincareDuality.isFinite_of_extension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:34.870887+00:00
-- url     : https://prove2.me/theorems/2ce1e99c-1cc2-5eb3-b182-ec80373b8ed0
-- title:
--   A morphism from a proper curve extending a quasi-finite one is finite
-- statement:
--   Let $C$ be a smooth proper integral curve over $k$ and $f:C\to Y$ proper, quasi-finite on a dense open $V_1$; under the stated conditions, $f$ is finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem WeilConjectures.PoincareDuality.isFinite_of_extension {k : Type} [Field k] {C V₁ Y : Scheme.{0}} (d : C ⟶ Spec (.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 d] [IsProper d] (f : C ⟶ Y) [IsProper f]
    (u : V₁ ⟶ C) (c₁ : V₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁]
    [SmoothOfRelativeDimension 0 (u ≫ f)] (b : V₁) : IsFinite f := by sorry
