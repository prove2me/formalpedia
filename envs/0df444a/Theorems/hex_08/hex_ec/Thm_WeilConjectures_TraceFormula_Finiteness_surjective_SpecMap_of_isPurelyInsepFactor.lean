-- Prove2me | Theorems.hex_08.hex_ec.Thm_WeilConjectures_TraceFormula_Finiteness_surjective_SpecMap_of_isPurelyInsepFactor
-- name    : WeilConjectures.TraceFormula.Finiteness.surjective_SpecMap_of_isPurelyInsepFactor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:55:03.244176+00:00
-- url     : https://prove2.me/theorems/08ec5a0c-89de-5f9e-beed-e51c075b9a95
-- title:
--   Purely inseparable finite maps are surjective on spectra
-- statement:
--   If $\beta:C\to D$ is a purely inseparable factor (`IsPurelyInsepFactor`), then $\operatorname{Spec}\beta$ is surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {C D : CommRingCat.{u}} {β : C ⟶ D}

theorem WeilConjectures.TraceFormula.Finiteness.surjective_SpecMap_of_isPurelyInsepFactor (hβ : IsPurelyInsepFactor β) :
    Surjective (Spec.map β) := by sorry
