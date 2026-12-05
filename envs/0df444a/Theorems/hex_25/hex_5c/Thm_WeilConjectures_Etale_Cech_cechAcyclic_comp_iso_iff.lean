-- Prove2me | Theorems.hex_25.hex_5c.Thm_WeilConjectures_Etale_Cech_cechAcyclic_comp_iso_iff
-- name    : WeilConjectures.Etale.Cech.cechAcyclic_comp_iso_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:15.754134+00:00
-- url     : https://prove2.me/theorems/255cdf40-69cc-54f0-b464-b00839c77545
-- title:
--   Čech acyclicity is invariant under composing the family with an isomorphism of the target
-- statement:
--   Let $\mathcal U$ be a family of maps to $U'$, $e:U'\cong U$ an isomorphism and $F$ a presheaf of abelian groups. Then $F$ is Čech acyclic for the family $\mathcal U$ composed with $e$ (a family over $U$) if and only if it is Čech acyclic for $\mathcal U$.
-- source:
--   Auxiliary lemma of this formalization (standard Čech cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_8c.hex_56.Def_WeilConjectures_Etale_CechTransport

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Cech
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency.types false
universe w v v' u u'
variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasFiniteWidePullbacks C']
variable {U U' : C} (𝒰 : Family.{w} U') (e : U' ≅ U)
variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})

theorem WeilConjectures.Etale.Cech.cechAcyclic_comp_iso_iff : CechAcyclic (compFam 𝒰 e) F ↔ CechAcyclic 𝒰 F := by sorry
