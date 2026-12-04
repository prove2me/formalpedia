-- Prove2me | Theorems.hex_09.hex_66.Thm_LefebvreLemmas_alg_exponent_three_conj_commute
-- name    : LefebvreLemmas.alg_exponent_three_conj_commute
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.474502+00:00
-- url     : https://prove2.me/theorems/096693db-5c0f-5fc2-b23d-9a32444fd842
-- title:
--   Exponent three conj commute
-- statement:
--   Let $G$ be a group of exponent $3$ ($g^3 = 1$ for all $g$). Then every element commutes with all of its
--   conjugates: $x \cdot (yxy^{-1}) = (yxy^{-1}) \cdot x$ for all $x, y \in G$. (Both sides equal $y^{-1}x^{-1}y$,
--   using $(xy)^3 = (xy^{-1})^3 = y^3 = 1$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical fact that groups of exponent 3 are 2-Engel).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_exponent_three_conj_commute {G : Type*} [Group G] (h : ∀ g : G, g ^ 3 = 1) (x y : G) :
    x * (y * x * y⁻¹) = (y * x * y⁻¹) * x := by sorry
end LefebvreLemmas
