-- Prove2me | Theorems.hex_04.hex_bc.Thm_AlgebraicGeometry_connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
-- name    : AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:26.086182+00:00
-- url     : https://prove2.me/theorems/04bc18e0-20e1-521d-97d1-2aca9ca265de
-- title:
--   $X^0$ is a neighbourhood of its closed fibre over a discrete valuation ring
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $R$ be a discrete valuation ring, $f:X\to\operatorname{Spec}R$ smooth with $X$ noetherian and a section $\sigma$, and $x\in X^0$ over the closed point. Then $X^0$ is a neighbourhood of $x$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.5 (tag 055Q), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f] [IsNoetherian X]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (x : X) (hx : f x = IsLocalRing.closedPoint R)
    (hx0 : x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))) :
    {z : X | z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))} ∈ nhds x := by sorry
