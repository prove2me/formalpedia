-- Prove2me | Theorems.hex_27.hex_3e.Thm_WeilConjectures_TraceFormula_Proj_isIso_higherDirectImageBaseChange_P1
-- name    : WeilConjectures.TraceFormula.Proj.isIso_higherDirectImageBaseChange_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:54.375761+00:00
-- url     : https://prove2.me/theorems/273e1d43-bfec-57e0-a4d9-9c42b1074cf0
-- title:
--   Proper base change for the projective line
-- statement:
--   For the projective line $Y\to W$ (a base change of $\mathbb P^1_{\mathbb Z}$) and a pullback square along $W'\to W$, the base change map $g^*R^nf_*G\to R^nf'_*g'^*G$ is an isomorphism for every torsion sheaf $G$ and every $n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {W Y W' Y' : Scheme.{0}} {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ}
  (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
  {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [IsClosedImmersion g] [IsLocallyNoetherian W]
  (hW : HasESurj W)
include hY hW

theorem WeilConjectures.TraceFormula.Proj.isIso_higherDirectImageBaseChange_P1 (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (hG : HenselPair.IsTorsionSheaf G) : IsIso (higherDirectImageBaseChange h n G) := by sorry
