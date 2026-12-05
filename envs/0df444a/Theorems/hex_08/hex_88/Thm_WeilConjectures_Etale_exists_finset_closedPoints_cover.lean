-- Prove2me | Theorems.hex_08.hex_88.Thm_WeilConjectures_Etale_exists_finset_closedPoints_cover
-- name    : WeilConjectures.Etale.exists_finset_closedPoints_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:12.775327+00:00
-- url     : https://prove2.me/theorems/0888919d-c337-547c-bdd5-5f73878004de
-- title:
--   Finitely many neighbourhoods of closed points cover a quasi-compact scheme of finite type over a field
-- statement:
--   Let $X$ be a quasi-compact scheme locally of finite type over a field $K$, and for each closed point $x$ let $O(x)$ be an open set containing $x$. Then there is a finite set $s$ of closed points such that the $O(x)$, $x\in s$, cover $X$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.16.10 (tag 02J6, a scheme locally of finite type over a field is Jacobson), p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open AlgebraicGeometry Topology

theorem WeilConjectures.Etale.exists_finset_closedPoints_cover {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [CompactSpace X] (O : X → Set X)
    (hO : ∀ x, IsClosed ({x} : Set X) → IsOpen (O x) ∧ x ∈ O x) :
    ∃ s : Finset X, (∀ x ∈ s, IsClosed ({x} : Set X)) ∧ ∀ y : X, ∃ x ∈ s, y ∈ O x := by sorry
