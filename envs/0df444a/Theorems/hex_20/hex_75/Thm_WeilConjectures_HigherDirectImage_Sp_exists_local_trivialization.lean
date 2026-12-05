-- Prove2me | Theorems.hex_20.hex_75.Thm_WeilConjectures_HigherDirectImage_Sp_exists_local_trivialization
-- name    : WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:05.408865+00:00
-- url     : https://prove2.me/theorems/207516fa-09bd-5c33-bdd3-83e089712743
-- title:
--   Local trivialization from bijective specializations
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. Let $S$ be locally noetherian and $F$ abelian on $S_{\text{ét}}$ with finite stalks and bijective specialization maps. Every $x\in S$ is in the image of an étale $g:V\to S$ with $g^*F$ finite locally constant.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 75.5 (tag 0GJ7), p. 133. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Sp
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}} [IsLocallyNoetherian S] {F : SmallEtaleAbelianSheaf S}

theorem WeilConjectures.HigherDirectImage.Sp.exists_local_trivialization (hfin : FiniteStalks F) (hsp : SpBijective F) (x : S) :
    ∃ (V : Scheme.{u}) (g : V ⟶ S) (_ : Etale g), x ∈ Set.range g ∧
      IsFiniteLocallyConstant ((smallEtalePullback g).obj F) := by sorry
