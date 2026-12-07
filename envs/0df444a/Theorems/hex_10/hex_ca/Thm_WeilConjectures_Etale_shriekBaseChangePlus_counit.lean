-- Prove2me | Theorems.hex_10.hex_ca.Thm_WeilConjectures_Etale_shriekBaseChangePlus_counit
-- name    : WeilConjectures.Etale.shriekBaseChangePlus_counit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:12.7472+00:00
-- url     : https://prove2.me/theorems/10cad133-13c5-5bf7-938b-7ea7f6461347
-- title:
--   Base change of the counit of $j_!\dashv j^*$
-- statement:
--   For a cartesian square $(u,j',j,i)$ with $j$, $j'$ open immersions and $M\in D^+(P)$, $i^*$ of the counit $j_!j^*M\to M$ equals the base change $i^*j_!\cong j'_!u^*$ at $j^*M$, followed by $j'_!$ of $u^*j^*\cong j'^*i^*$ and the counit of $j'_!\dashv j'^*$ at $i^*M$.
--   `shriekBaseChangePlus h` is the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on $D^+$ for a cartesian square $h$ over an open immersion $j$, and `restrBaseChangePlus h` the restriction isomorphism $j'^*v_P^*\cong v_U^*j^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4, end of the proof, p. 224; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_47.Def_WeilConjectures_Etale_ShriekBaseChangePlusCounitDefs

attribute [local instance] WeilConjectures.Etale.o3bc5fcSolShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.TraceFormula.Additivity (pullPlus)


open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {i : P' ⟶ P} {u : U' ⟶ U}
  {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)

theorem WeilConjectures.Etale.shriekBaseChangePlus_counit (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)) :
    (pullPlus (smallEtalePullback i)).map
        ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).counit.app M) =
      (shriekBaseChangePlus h).hom.app ((pullPlus (restr j)).obj M) ≫
        (pullPlus (shriek j')).map ((restrBaseChangePlus h).hom.app M) ≫
          (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j').counit.app
            ((pullPlus (smallEtalePullback i)).obj M) := by sorry
