-- Prove2me | Theorems.hex_12.hex_65.Thm_WeilConjectures_Etale_HenselPair_injective_unit_top
-- name    : WeilConjectures.Etale.HenselPair.injective_unit_top
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:33.131476+00:00
-- url     : https://prove2.me/theorems/12650757-50ca-55b0-b40b-b4ac1048c383
-- title:
--   Global sections inject into sections over a subscheme meeting no proper open neighbourhood
-- statement:
--   Let $i:Z\to X$ be a morphism of schemes (universe $u$) such that every open subset of $X$ containing the image of $i$ is all of $X$. For every abelian sheaf $F$ on $X_{ét}$, the unit $F\to i_*i^{*}F$ is injective on global sections.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.6 (tag 09ZH): for a henselian pair $(A,I)$, $\Gamma(\operatorname{Spec}A,F)=\Gamma(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures.Etale
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem WeilConjectures.Etale.HenselPair.injective_unit_top
    (hZ : ∀ U : Set X, IsOpen U → Set.range i ⊆ U → U = Set.univ)
    (F : SmallEtaleAbelianSheaf X) :
    Function.Injective
      (((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op (topEtale X))) := by sorry
