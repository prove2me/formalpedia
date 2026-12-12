-- Prove2me | Theorems.hex_18.hex_ae.Thm_GaussianResultant_quadratic_power_difference
-- name    : GaussianResultant.quadratic_power_difference
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T13:14:19.767096+00:00
-- url     : https://prove2.me/theorems/18ae8e4d-5057-57a3-8e29-325f70c3930d
-- title:
--   A constant resultant for the Gaussian quadratic and a power difference
-- statement:
--   If $R$ is a commutative ring and $n\equiv3\pmod4$, then
--   $$\operatorname{Res}(X^2+1,X^n-X)=4$$
--   in $R$. No assumption on the characteristic is needed.
-- source:
--   Multiplicativity and the linear-factor evaluation rule for the polynomial resultant, Mathlib.RingTheory.Polynomial.Resultant.Basic (Lean handoff G2).

import Mathlib
open Polynomial

theorem GaussianResultant.quadratic_power_difference (R : Type*) [CommRing R] (n : ℕ)
    (hn : n % 4 = 3) :
    ((X : R[X]) ^ 2 + 1).resultant (X ^ n - X) = 4 := by sorry
