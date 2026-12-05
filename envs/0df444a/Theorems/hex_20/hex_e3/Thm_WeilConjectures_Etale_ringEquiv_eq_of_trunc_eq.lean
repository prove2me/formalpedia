-- Prove2me | Theorems.hex_20.hex_e3.Thm_WeilConjectures_Etale_ringEquiv_eq_of_trunc_eq
-- name    : WeilConjectures.Etale.ringEquiv_eq_of_trunc_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:28.242915+00:00
-- url     : https://prove2.me/theorems/20e34dad-3bc8-515b-9c79-863fd9a138e1
-- title:
--   Isomorphisms to $A[[t]]$ are determined by their truncations
-- statement:
--   Two ring isomorphisms $e_1,e_2:C\cong A[[t]]$ whose truncations modulo $t^n$ agree (in $A[t]/(t^n)$) for all $n$ are equal.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients

set_option autoImplicit false
open Polynomial

theorem WeilConjectures.Etale.ringEquiv_eq_of_trunc_eq {A C : Type} [CommRing A] [CommRing C]
    (e₁ e₂ : C ≃+* PowerSeries A)
    (h : ∀ n z, Ideal.Quotient.mk (polynomialPowerIdeal A n) (PowerSeries.trunc n (e₁ z)) =
      Ideal.Quotient.mk (polynomialPowerIdeal A n) (PowerSeries.trunc n (e₂ z))) :
    e₁ = e₂ := by sorry
