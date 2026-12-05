-- Prove2me | Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
-- name    : WeilConjectures.Homological.homology_injective_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:26.778076+00:00
-- url     : https://prove2.me/theorems/0d60d246-ffc9-51b5-8624-4aa0182b3702
-- title:
--   Maps from a complex bounded by $e$ to an object in degree $e$ are determined by $H^e$
-- statement:
--   Let $K\in D^+(\mathcal A)$ be concentrated in degrees $\le e$ and $M\in\mathcal A$. Two maps $f,g:K\to M[-e]$ with $H^e(f)=H^e(g)$ are equal.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.homology_injective_isLE (e : ℤ) {K : DerivedCategory.Plus A} [K.IsLE e] {M : A}
    {f g : K ⟶ (DerivedCategory.Plus.singleFunctor A e).obj M}
    (h : (DerivedCategory.Plus.homologyFunctor A e).map f =
      (DerivedCategory.Plus.homologyFunctor A e).map g) : f = g := by sorry
