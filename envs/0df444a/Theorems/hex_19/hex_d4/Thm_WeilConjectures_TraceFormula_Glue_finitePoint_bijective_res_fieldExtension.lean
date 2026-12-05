-- Prove2me | Theorems.hex_19.hex_d4.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_bijective_res_fieldExtension
-- name    : WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:37.806156+00:00
-- url     : https://prove2.me/theorems/19d46592-c33d-5fb7-95b2-be7926b85377
-- title:
--   Cohomology is invariant under algebraic extension of a separably closed field
-- statement:
--   Let $\kappa\subset\kappa'$ be an algebraic extension with $\kappa$ separably closed, $Z$ a $\kappa$-scheme and $Z'=Z\otimes_\kappa\kappa'$ with $v:Z'\to Z$. For every abelian étale sheaf $F$ on $Z$ and every $q$, the restriction map $\mathrm{Ext}^q$-cohomology of $F$ on $Z$ to that of $v^*F$ on $Z'$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension
    (κ κ' : Type) [Field κ] [Field κ'] [IsSepClosed κ]
    [Algebra κ κ'] [Algebra.IsAlgebraic κ κ']
    {Z Z' : Scheme.{0}} {p : Z ⟶ Spec (.of κ)}
    {p' : Z' ⟶ Spec (.of κ')} {v : Z' ⟶ Z}
    (h : IsPullback v p' p (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))))
    (F : SmallEtaleAbelianSheaf Z) (q : ℕ) :
    Function.Bijective (GabberAffine.res v F q) := by sorry
