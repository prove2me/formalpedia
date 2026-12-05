-- Prove2me | Theorems.hex_2b.hex_a7.Thm_AlgebraicGeometry_exists_isOpen_forall_fibre_nowhereDense_of_smooth
-- name    : AlgebraicGeometry.exists_isOpen_forall_fibre_nowhereDense_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:32.702838+00:00
-- url     : https://prove2.me/theorems/2ba727a4-2650-5340-8fe9-8f165c7a3aec
-- title:
--   Nowhere density in fibres spreads out from the generic fibre
-- statement:
--   Let $f:X\to Y$ be smooth and quasi-compact with $Y$ noetherian and irreducible with generic point $\eta$, and $Z\subseteq X$ closed with $Z\cap X_\eta$ nowhere dense in $X_\eta$. There is an open $V\ni\eta$ such that $Z\cap X_y$ is nowhere dense in $X_y$ for all $y\in V$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 24.3 (tag 054X), p. 68. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.exists_isOpen_forall_fibre_nowhereDense_of_smooth
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y]
    (η : Y) (hη : closure ({η} : Set Y) = Set.univ) (Z : Set X) (hZ : IsClosed Z)
    (hgen : ∀ W : Set X, IsOpen W → (W ∩ f ⁻¹' {η}).Nonempty → ¬ W ∩ f ⁻¹' {η} ⊆ Z) :
    ∃ V : Set Y, IsOpen V ∧ η ∈ V ∧
      ∀ y ∈ V, ∀ W : Set X, IsOpen W → (W ∩ f ⁻¹' {y}).Nonempty → ¬ W ∩ f ⁻¹' {y} ⊆ Z := by sorry
