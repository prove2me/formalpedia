-- Prove2me | Theorems.hex_3a.hex_3b.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC_zero
-- name    : WeilConjectures.TraceFormula.Proj.homologyMap_betaBC_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:01:20.203434+00:00
-- url     : https://prove2.me/theorems/3a3b47dc-124f-5074-a8b6-bf795d4c5869
-- title:
--   Base change on pushforwards through resolutions in degree zero
-- statement:
--   In degree 0, the map induced by `betaBC` on homology corresponds, through `eZero`, to the base change map $g^*f_*F\to f'_*g'^*F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
include hψ

theorem WeilConjectures.TraceFormula.Proj.homologyMap_betaBC_zero :
    (smallEtalePullback g).map (eZero f R) ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) 0).inv ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) 0 =
      (bcMap h).app F ≫ eZero f' R' := by sorry
