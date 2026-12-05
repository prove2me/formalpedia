-- Prove2me | Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
-- name    : WeilConjectures.PoincareDuality.AcycLocal.tBase_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:38.789449+00:00
-- url     : https://prove2.me/theorems/39017d78-45d9-5f8f-aa20-f86e5a9dfa87
-- title:
--   The henselization along (I, X) is flat over A
-- statement:
--   The map $A\to$ `THens A I` is flat.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale.Henselization WeilConjectures.Etale
variable (A : Type) [CommRing A] (I : Ideal A)

theorem WeilConjectures.PoincareDuality.AcycLocal.tBase_flat : (tBase A I).Flat := by sorry
