-- Prove2me | Theorems.hex_19.hex_9c.Thm_WeilConjectures_Etale_RSStrict_exists_small_neighbourhood_mapping
-- name    : WeilConjectures.Etale.RSStrict.exists_small_neighbourhood_mapping
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:41.324726+00:00
-- url     : https://prove2.me/theorems/199c4213-8719-5266-ac08-75fe5427c04f
-- title:
--   The small cofinal system of affine neighbourhoods is cofinal
-- statement:
--   Let $a:\operatorname{Spec}K\to X$ be a geometric point ($K$ separably closed) and $N$ an étale neighbourhood of $a$. Some member of the small cofinal system $(J_0(i))_{i\in I_0}$ of affine étale neighbourhoods of $a$ maps to $N$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.RSStrict.exists_small_neighbourhood_mapping {K : Type} [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (a : Spec (.of K) ⟶ X) (N : Nbhd a) :
    ∃ i : I₀ a, Nonempty ((J₀ a).obj i ⟶ N) := by sorry
