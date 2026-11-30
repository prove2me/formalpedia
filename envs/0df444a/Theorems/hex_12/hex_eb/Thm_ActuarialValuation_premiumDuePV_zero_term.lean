-- Prove2me | Theorems.hex_12.hex_eb.Thm_ActuarialValuation_premiumDuePV_zero_term
-- name    : ActuarialValuation.premiumDuePV_zero_term
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T22:36:37.582445+00:00
-- url     : https://prove2.me/theorems/12eb0042-95a8-449f-89d1-e56f9a3c988b
-- title:
--   A zero-term contract has no premiums
-- statement:
--   The empty finite payment range has zero value.
--
--   **Mathematical statement**
--
--   $$
--   Y_0(\omega)=0
--   $$
-- source:
--   Dickson, Hardy and Waters (2009 first edition), Actuarial Mathematics for Life Contingent Risks, Chapter 6 §6.4 (net future-loss PV) and §6.5.1, equation (6.1) (net equivalence principle), equation (6.2) (worked endowment net premium); https://doi.org/10.1017/CBO9780511800146; finite n-year assurance from Life Contingencies Ch. 3 §3.2.2 (3.8), https://openacttextdev.github.io/LifeCon/C-SimpleBenefit.html

import Mathlib
import Definitions.hex_d5.hex_1a.Def_actuarial_termAssurancePV
import Definitions.hex_aa.hex_e3.Def_actuarial_premiumDuePV
open MeasureTheory

namespace ActuarialValuation

theorem premiumDuePV_zero_term {Ω : Type*} (K : Ω → ℕ) (v : ℝ) (n : ℕ) (ω : Ω)
    :
    premiumDuePV K v 0 ω = 0 := by sorry

end ActuarialValuation
