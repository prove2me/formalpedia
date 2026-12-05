-- Prove2me | Theorems.hex_22.hex_94.Thm_AlgebraicGeometry_isConstructible_connectedComponentIn_fibre_of_smooth
-- name    : AlgebraicGeometry.isConstructible_connectedComponentIn_fibre_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:04:56.809665+00:00
-- url     : https://prove2.me/theorems/229483a4-556a-5bf1-9748-94f8ba70b51c
-- title:
--   $X^0$ is constructible
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $f:X\to Y$ be smooth and quasi-compact with $X$, $Y$ noetherian and a section $\sigma$. Then $X^0$ is constructible in $X$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.4 (tag 055P), p. 86. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isConstructible_connectedComponentIn_fibre_of_smooth
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y] [IsNoetherian X]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) :
    Topology.IsConstructible {x : X | x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))} := by sorry
