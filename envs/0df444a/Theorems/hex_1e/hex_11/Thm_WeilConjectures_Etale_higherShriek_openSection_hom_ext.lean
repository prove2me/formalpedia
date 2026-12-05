-- Prove2me | Theorems.hex_1e.hex_11.Thm_WeilConjectures_Etale_higherShriek_openSection_hom_ext
-- name    : WeilConjectures.Etale.higherShriek_openSection_hom_ext
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:31:41.881175+00:00
-- url     : https://prove2.me/theorems/1e110478-943d-5940-97e6-c96354bbd6ba
-- title:
--   Maps out of the degree-zero compactly supported image along an open section are determined by restriction
-- statement:
--   Let $\sigma:U\to X$ be an open immersion, $M$ a sheaf on $U$, $F\cong R^0(\sigma,1_X)_!M$ and $f,g:F\to N$. If $\sigma^*f=\sigma^*g$, then $f=g$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (a), p. 216. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higherShriek_openSection_hom_ext {U X : Scheme.{0}} (σ : U ⟶ X) [IsOpenImmersion σ]
    {M : SmallEtaleAbelianSheaf U} {F N : SmallEtaleAbelianSheaf X}
    (e : F ≅ (RfShriek.higher σ (𝟙 X) 0).obj M) (f g : F ⟶ N)
    (h : (smallEtalePullback σ).map f = (smallEtalePullback σ).map g) : f = g := by sorry
