-- Prove2me | Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app
-- name    : WeilConjectures.Etale.smallEtalePushforwardId_hom_app_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:56:42.42379+00:00
-- url     : https://prove2.me/theorems/31be6f8e-e708-51b3-afe4-808a42549bb5
-- title:
--   Sections of the identification of the pushforward along the identity
-- statement:
--   For a scheme $X$, an abelian sheaf $G$ on its small étale site and an étale $V\to X$: the component at $G$ and $V$ of the isomorphism $(\mathrm{id}_X)_*G\cong G$ (`smallEtalePushforwardId`) is the restriction of $G$ along the canonical map $V\to V\times_XX$.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open private smallEtaleBaseChangeIdIso in FiniteFields.Etale.smallEtalePushforwardId
open private smallEtaleBaseChangeCompIso in FiniteFields.Etale.smallEtalePushforwardComp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.Etale.smallEtalePushforwardId_hom_app_app (X : Scheme.{u}) (G : SmallEtaleAbelianSheaf X)
    (V : X.Etale) :
    ((smallEtalePushforwardId X).hom.app G).hom.app (op V) =
      G.obj.map (MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) V.hom (by simp))
        (pullback.lift_snd _ _ _) trivial : V ⟶ (smallEtaleBaseChange (𝟙 X)).obj V).op := by sorry
