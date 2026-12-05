-- Prove2me | Theorems.hex_2d.hex_ed.Thm_WeilConjectures_TraceFormula_Finiteness_isomRepr_of_lcc
-- name    : WeilConjectures.TraceFormula.Finiteness.isomRepr_of_lcc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:14.51952+00:00
-- url     : https://prove2.me/theorems/2ded1ef2-1d88-511f-8014-d2b7bf0d7b6d
-- title:
--   Isomorphisms with a constant sheaf are representable
-- statement:
--   For a finite locally constant abelian étale sheaf $L$ on $X$ and a finite abelian group $M$, `IsomRepr L M` holds: the functor of isomorphisms between $L$ and the constant sheaf $M$ is represented by a finite étale $X$-scheme.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

theorem WeilConjectures.TraceFormula.Finiteness.isomRepr_of_lcc (hL : IsFiniteLocallyConstant L) (M : Ab.{u + 1}) [Finite (ToType M)] :
    IsomRepr L M := by sorry
