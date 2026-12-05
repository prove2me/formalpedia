-- Prove2me | Theorems.hex_2c.hex_a2.Thm_WeilConjectures_Etale_TraceFlat_isIso_of_diagonal_matrix
-- name    : WeilConjectures.Etale.TraceFlat.isIso_of_diagonal_matrix
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:28.604898+00:00
-- url     : https://prove2.me/theorems/2ca2478f-1011-5f26-8146-5ab6c188cb50
-- title:
--   A morphism with an invertible diagonal block matrix is an isomorphism
-- statement:
--   In a preadditive category, let $g:S\to T$, with jointly epimorphic $l_t:D_t\to S$ ($t\in I$ finite) and jointly monomorphic $r_s:T\to E_s$, and an injection $i:I\to J$. If each $l_t\,g\,r_{i(t)}$ is invertible, $l_t\,g\,r_s=0$ for $s\ne i(t)$, and $r_s=0$ for $s$ outside the image of $i$, then $g$ is an isomorphism.
-- source:
--   Auxiliary lemma of this formalization (category theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem WeilConjectures.Etale.TraceFlat.isIso_of_diagonal_matrix {A : Type*} [Category A] [Preadditive A]
    {I J : Type*} [Fintype I] {S T : A} (D : I → A) (E : J → A)
    (i : I → J) (hi : Function.Injective i) (g : S ⟶ T)
    (l : ∀ t, D t ⟶ S) (r : ∀ t, T ⟶ E t)
    (hl : ∀ {Z : A} {m n : S ⟶ Z}, (∀ t, l t ≫ m = l t ≫ n) → m = n)
    (hr : ∀ {Z : A} {m n : Z ⟶ T}, (∀ t, m ≫ r t = n ≫ r t) → m = n)
    (hdiag : ∀ t, IsIso (l t ≫ g ≫ r (i t)))
    (hoff : ∀ t s, i t ≠ s → l t ≫ g ≫ r s = 0)
    (hzero : ∀ s, (∀ t, i t ≠ s) → r s = 0) : IsIso g := by sorry
