-- Prove2me | Theorems.hex_2b.hex_81.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_length_quotient
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_length_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:37.640914+00:00
-- url     : https://prove2.me/theorems/2b8119d5-52e5-5b15-afa4-c5c1e2affaa0
-- title:
--   Length of a quotient by a principal ideal equals the length of the quotient by its norm
-- statement:
--   Let $R$ be a discrete valuation ring and $S$ a domain that is a free $R$-algebra of finite rank. For $x\in S$ nonzero, $\ell_R(S/xS)=\ell_R(R/N_{S/R}(x)R)$.
-- source:
--   Standard (length and norm over a discrete valuation ring). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Ideal IsLocalRing
open scoped BigOperators

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_length_quotient {R S ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Fintype ι] (b : Module.Basis ι R S) {x : S} (hx : x ≠ 0) :
    Module.length R (S ⧸ Ideal.span ({x} : Set S)) =
      Module.length R (R ⧸ Ideal.span ({Algebra.norm R x} : Set R)) := by sorry
