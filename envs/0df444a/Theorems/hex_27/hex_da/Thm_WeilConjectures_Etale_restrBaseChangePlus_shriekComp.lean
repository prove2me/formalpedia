-- Prove2me | Theorems.hex_27.hex_da.Thm_WeilConjectures_Etale_restrBaseChangePlus_shriekComp
-- name    : WeilConjectures.Etale.restrBaseChangePlus_shriekComp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:08.543159+00:00
-- url     : https://prove2.me/theorems/27dad829-bfa9-5ad0-b588-bd2f22159958
-- title:
--   Restriction of the base change of $(j_Pj)_!$ to $P$ is the base change of $j_!$
-- statement:
--   For cartesian squares $h_j$, $h_P$ over open immersions and $K\in D^+(U)$, the restriction base change on $P$ at $(j_Pj)_!K$, followed by $j_P'^*$ of the base change of $(j_Pj)_!$ and $j_P'^*(j'_Pj')_!\cong j'_!$, equals $v_P^*$ of $j_P^*(j_Pj)_!\cong j_!$ followed by the base change of $j_!$.
--   `shriekBaseChangePlus h` is the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on $D^+$ for a cartesian square $h$ over an open immersion $j$, and `restrBaseChangePlus h` the restriction isomorphism $j'^*v_P^*\cong v_U^*j^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4, end of the proof, p. 224; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_2a.Def_WeilConjectures_Etale_RestrBaseChangePlusShriekCompDefs

attribute [local instance] WeilConjectures.Etale.o3bc5fhSolShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

theorem WeilConjectures.Etale.restrBaseChangePlus_shriekComp (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (restrBaseChangePlus hP).hom.app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (pullPlus (restr jP')).map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K) ≫
        (pullPlus (restr jP')).map ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j'
          jP').hom.app ((pullPlus (smallEtalePullback vU)).obj K)) ≫
        (openShriekUnitNatIso jP').inv.app
          ((pullPlus (shriek j')).obj ((pullPlus (smallEtalePullback vU)).obj K)) =
      (pullPlus (smallEtalePullback vP)).map
          ((pullPlus (restr jP)).map
              ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
            (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K)) ≫
        (shriekBaseChangePlus hj).hom.app K := by sorry
