-- Prove2me | Theorems.hex_03.hex_70.Thm_WeilConjectures_Etale_exists_factor_through_image
-- name    : WeilConjectures.Etale.exists_factor_through_image
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:23.407207+00:00
-- url     : https://prove2.me/theorems/03709089-e137-52d5-bcd5-6f2b93b80c78
-- title:
--   Factorization through the scheme-theoretic image
-- statement:
--   Let $i:X\to Y$ be quasi-compact, $i':X\to Y'$, and $g:\operatorname{im}(i)\to Y'$ with $g\circ i_0=i'$, where $i_0:X\to\operatorname{im}(i)$. Then there is $g':\operatorname{im}(i)\to\operatorname{im}(i')$ with $\iota'\circ g'=g$ and $g'\circ i_0=i'_0$ ($\iota'$ the closed immersion of $\operatorname{im}(i')$, $i'_0:X\to\operatorname{im}(i')$).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.1 (tag 01R6, scheme theoretic image), p. 9; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.exists_factor_through_image {X Y Y' : Scheme.{0}} (i : X ⟶ Y) [QuasiCompact i]
    (i' : X ⟶ Y') (g : i.image ⟶ Y') (hg : i.toImage ≫ g = i') :
    ∃ g' : i.image ⟶ i'.image, g' ≫ i'.imageι = g ∧ i.toImage ≫ g' = i'.toImage := by sorry
