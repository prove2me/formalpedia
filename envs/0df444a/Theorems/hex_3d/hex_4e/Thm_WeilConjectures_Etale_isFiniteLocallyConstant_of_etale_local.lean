-- Prove2me | Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
-- name    : WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:37:39.976176+00:00
-- url     : https://prove2.me/theorems/3d4e4a75-f34c-4274-a59e-733d5e13be54
-- title:
--   Being finite locally constant is étale local
-- statement:
--   Let $X$ be a scheme, $F$ an abelian sheaf on $X_{\mathrm{et}}$, and for each point $x\in X$ an étale morphism $g_x:V_x\to X$ whose image contains $x$. If every $g_x^*F$ is finite locally constant, then $F$ is finite locally constant.
-- source:
--   Auxiliary lemma of this formalization (standard étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.isFiniteLocallyConstant_of_etale_local {F : SmallEtaleAbelianSheaf X}
    (V : X → Scheme.{u}) (g : ∀ x, V x ⟶ X) [∀ x, Etale (g x)] (hx : ∀ x, x ∈ Set.range (g x))
    (hF : ∀ x, IsFiniteLocallyConstant ((smallEtalePullback (g x)).obj F)) :
    IsFiniteLocallyConstant F := by sorry
