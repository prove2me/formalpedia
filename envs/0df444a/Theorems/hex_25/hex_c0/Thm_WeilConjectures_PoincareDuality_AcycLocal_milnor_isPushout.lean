-- Prove2me | Theorems.hex_25.hex_c0.Thm_WeilConjectures_PoincareDuality_AcycLocal_milnor_isPushout
-- name    : WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:34:36.76317+00:00
-- url     : https://prove2.me/theorems/25c0d0b3-98b7-5a1b-a63e-bec5904798de
-- title:
--   The Milnor ring is a pushout
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. `milnorRing` is the pushout $\mathcal O^{sh}_a\otimes_AK$ of $A\to\mathcal O^{sh}_a$ and $A\to K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.AcycLocal.milnor_isPushout :
    IsPushout (baseA f a) (baseK t) (oshToMilnor t f a) (kToMilnor t f a) := by sorry
