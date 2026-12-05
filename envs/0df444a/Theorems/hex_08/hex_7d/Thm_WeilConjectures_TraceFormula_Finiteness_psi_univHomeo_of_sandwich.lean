-- Prove2me | Theorems.hex_08.hex_7d.Thm_WeilConjectures_TraceFormula_Finiteness_psi_univHomeo_of_sandwich
-- name    : WeilConjectures.TraceFormula.Finiteness.psi_univHomeo_of_sandwich
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:07.249398+00:00
-- url     : https://prove2.me/theorems/087dcd57-552c-56b8-a7f9-fb18780a2d09
-- title:
--   The map of strict henselizations along a Frobenius sandwich
-- statement:
--   In the Frobenius sandwich setting of this file, `psi g s'` is integral, universally injective and surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')
include hFX hFX' hk hk'

theorem WeilConjectures.TraceFormula.Finiteness.psi_univHomeo_of_sandwich :
    IsIntegralHom (WeilConjectures.Etale.ShStalk.psi g s') ∧ UniversallyInjective (WeilConjectures.Etale.ShStalk.psi g s') ∧ Surjective (WeilConjectures.Etale.ShStalk.psi g s') := by sorry
