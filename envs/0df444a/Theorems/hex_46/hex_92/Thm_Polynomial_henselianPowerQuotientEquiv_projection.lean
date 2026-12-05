-- Prove2me | Theorems.hex_46.hex_92.Thm_Polynomial_henselianPowerQuotientEquiv_projection
-- name    : Polynomial.henselianPowerQuotientEquiv_projection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:02.226144+00:00
-- url     : https://prove2.me/theorems/46925181-3827-5eca-8a4f-7ec7feea594e
-- title:
--   `henselianPowerQuotientEquiv` commutes with projections
-- statement:
--   For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For $m\le n$, `henselianPowerQuotientEquiv R m` composed with the projection $R\langle t\rangle/(t^n)\to R\langle t\rangle/(t^m)$ equals the projection $R[t]/(t^n)\to R[t]/(t^m)$ composed with `henselianPowerQuotientEquiv R n`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianPowerQuotientEquiv_projection
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    {m n : ℕ} (h : m ≤ n) (z : henselianPowerQuotient R n) :
    henselianPowerQuotientEquiv R m (henselianPowerProjection R h z) =
      polynomialPowerProjection R h (henselianPowerQuotientEquiv R n z) := by sorry
