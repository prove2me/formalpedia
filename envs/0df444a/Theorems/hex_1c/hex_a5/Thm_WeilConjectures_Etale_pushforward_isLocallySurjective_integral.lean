-- Prove2me | Theorems.hex_1c.hex_a5.Thm_WeilConjectures_Etale_pushforward_isLocallySurjective_integral
-- name    : WeilConjectures.Etale.pushforward_isLocallySurjective_integral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:33.276474+00:00
-- url     : https://prove2.me/theorems/1ca5fe31-0df4-5ecb-a7bf-d353ba12fa22
-- title:
--   Pushforward along an integral morphism preserves local surjectivity
-- statement:
--   For an integral morphism $f:Y\to X$ and a locally surjective morphism $\varphi:G\to G''$ of abelian sheaves on $Y_{ét}$, $f_*\varphi$ is locally surjective.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 800000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.pushforward_isLocallySurjective_integral {G G'' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G'')
    [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((smallEtalePushforward f).map φ) := by sorry
