-- Prove2me | Theorems.hex_04.hex_88.Thm_WeilConjectures_HigherDirectImage_Curve_exists_section_of_smooth_of_isSepClosed
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:32.729403+00:00
-- url     : https://prove2.me/theorems/048873c2-3657-5445-af41-7212f1610a4b
-- title:
--   A nonempty smooth scheme over a separably closed field has a rational point
-- statement:
--   Let $\kappa$ be separably closed and $X$ a nonempty smooth $\kappa$-scheme. There is a section $\operatorname{Spec}\kappa\to X$ of the structure map.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry CategoryTheory
variable {κ : Type} [Field κ] [IsSepClosed κ]

theorem WeilConjectures.HigherDirectImage.Curve.exists_section_of_smooth_of_isSepClosed {X : Scheme.{0}} (c : X ⟶ Spec (.of κ))
    [Smooth c] [Nonempty X] :
    ∃ σ : Spec (.of κ) ⟶ X, σ ≫ c = 𝟙 _ := by sorry
