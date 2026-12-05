-- Prove2me | Theorems.hex_04.hex_60.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC
-- name    : WeilConjectures.TraceFormula.Proj.homologyMap_betaBC
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:42.694459+00:00
-- url     : https://prove2.me/theorems/04609bdb-7050-53e6-ac97-da48e4ddf73e
-- title:
--   Base change on higher direct images through resolutions
-- statement:
--   In degree $n+1$, the map induced by `betaBC` on homology corresponds, through the identifications of $R^{n+1}f_*$ and $R^{n+1}f'_*$ with the homology of the pushed-forward resolutions, to the base change map $g^*R^{n+1}f_*F\to R^{n+1}f'_*g'^*F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_e0.Def_WeilConjectures_TraceFormula_ProjBCHomology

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
variable (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
set_option maxHeartbeats 1600000
include hψ

theorem WeilConjectures.TraceFormula.Proj.homologyMap_betaBC (n : ℕ) :
    (smallEtalePullback g).map (higherDirectImageIsoHomology f R n).hom ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1)).inv ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) (n + 1) =
      higherDirectImageBaseChange h (n + 1) F ≫ (higherDirectImageIsoHomology f' R' n).hom := by sorry
