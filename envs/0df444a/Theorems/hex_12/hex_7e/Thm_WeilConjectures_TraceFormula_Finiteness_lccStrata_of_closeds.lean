-- Prove2me | Theorems.hex_12.hex_7e.Thm_WeilConjectures_TraceFormula_Finiteness_lccStrata_of_closeds
-- name    : WeilConjectures.TraceFormula.Finiteness.lccStrata_of_closeds
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:09:56.676567+00:00
-- url     : https://prove2.me/theorems/127e428c-3e24-5975-aea2-5cc0b0d8ba11
-- title:
--   Closed subsets are unions of locally constant strata
-- statement:
--   On a noetherian $X$, if `GenericStratumStep F` holds then every closed subset satisfies `LccStrata F`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)
variable {F}

theorem WeilConjectures.TraceFormula.Finiteness.lccStrata_of_closeds [IsNoetherian X] (hstep : GenericStratumStep F)
    (Z : TopologicalSpace.Closeds X) : LccStrata F (Z : Set X) := by sorry
