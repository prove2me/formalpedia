-- Prove2me | Theorems.hex_0c.hex_08.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_pullback_univHomeo
-- name    : WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_pullback_univHomeo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:54:02.330651+00:00
-- url     : https://prove2.me/theorems/0c08c86b-1bcd-573c-9d8d-f944d992b99d
-- title:
--   Local constancy descends along universal homeomorphisms
-- statement:
--   For $h:V'\to V$ with the étale-local lifting property, the unit of $h^*\dashv h_*$ being an isomorphism, if $h^*G$ is finite locally constant then so is $G$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessRadicialLcc

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {V' V : Scheme.{u}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

theorem WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_pullback_univHomeo (hL : EtaleLocalLiftHyp h)
    (G : SmallEtaleAbelianSheaf V)
    (hG : IsFiniteLocallyConstant ((smallEtalePullback h).obj G)) :
    IsFiniteLocallyConstant G := by sorry
