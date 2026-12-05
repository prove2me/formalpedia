-- Prove2me | Theorems.hex_3c.hex_7b.Thm_WeilConjectures_Etale_bijective_restrict_preimage_of_isIso
-- name    : WeilConjectures.Etale.bijective_restrict_preimage_of_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:33.937155+00:00
-- url     : https://prove2.me/theorems/3c7b5e64-d52f-5b16-9540-e607d7653932
-- title:
--   Bijectivity of restriction is invariant under isomorphism
-- statement:
--   Let $\varphi:X\to Y$ be an isomorphism and $W\subseteq Y$ open with $\Gamma(Y)\to\Gamma(W)$ bijective. Then $\Gamma(X)\to\Gamma(\varphi^{-1}W)$ is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.bijective_restrict_preimage_of_isIso {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsIso φ]
    (W : Y.Opens) (h : Function.Bijective (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)) :
    Function.Bijective (X.presheaf.map (homOfLE (le_top : φ ⁻¹ᵁ W ≤ ⊤)).op) := by sorry
