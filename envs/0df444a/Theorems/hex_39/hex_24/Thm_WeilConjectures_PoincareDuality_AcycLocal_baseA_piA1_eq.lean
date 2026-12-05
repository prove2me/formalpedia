-- Prove2me | Theorems.hex_39.hex_24.Thm_WeilConjectures_PoincareDuality_AcycLocal_baseA_piA1_eq
-- name    : WeilConjectures.PoincareDuality.AcycLocal.baseA_piA1_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:34:36.878564+00:00
-- url     : https://prove2.me/theorems/39249388-8f1b-531d-aff4-932a8b511bd8
-- title:
--   The base map for the affine line
-- statement:
--   For $a$ a geometric point of $\mathbb A^1_A$, the map $A\to\mathcal O^{sh}_a$ for the projection $\mathbb A^1_A\to\operatorname{Spec}A$ is `baseOSh a`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.AcycLocal.baseA_piA1_eq {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A))) : (baseA (piA1 A) a).hom = baseOSh a := by sorry
