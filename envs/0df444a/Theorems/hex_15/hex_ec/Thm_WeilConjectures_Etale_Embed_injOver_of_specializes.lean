-- Prove2me | Theorems.hex_15.hex_ec.Thm_WeilConjectures_Etale_Embed_injOver_of_specializes
-- name    : WeilConjectures.Etale.Embed.injOver_of_specializes
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:18.392881+00:00
-- url     : https://prove2.me/theorems/15ec91e8-2105-59a5-a04a-2bb5ee28e6ca
-- title:
--   Injectivity on stalks propagates along specializations for a locally constant source
-- statement:
--   Let $G'$ be isomorphic to the sheaf of locally constant $E$-valued functions on $W_{ét}$ (universe $u$), $\varphi:G'\to H'$, and $w_1\rightsquigarrow w_2$. If $\varphi$ is injective on the stalks at all geometric points over $w_1$, the same holds over $w_2$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {W : Scheme.{u}}

theorem WeilConjectures.Etale.Embed.injOver_of_specializes {E : Ab.{u + 1}} {G' H' : SmallEtaleAbelianSheaf W}
    (ε : G' ≅ LocConstU.LC (X := W) E) (φ : G' ⟶ H') {w₁ w₂ : W} (h12 : w₁ ⤳ w₂)
    (h : InjOver φ w₁) : InjOver φ w₂ := by sorry
