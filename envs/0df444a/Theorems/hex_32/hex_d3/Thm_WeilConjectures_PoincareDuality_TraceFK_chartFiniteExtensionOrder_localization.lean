-- Prove2me | Theorems.hex_32.hex_d3.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFiniteExtensionOrder_localization
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartFiniteExtensionOrder_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:14.171438+00:00
-- url     : https://prove2.me/theorems/32d3fa9f-a270-4829-b545-98543da8f042
-- title:
--   Orders are unchanged by localization
-- statement:
--   For $p$ disjoint from $M$ and $x$ in the fraction field, the order of $x$ at the prime of $M^{-1}A$ above $p$ equals its order at $p$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b1.hex_85.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalHeightOne

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Ideal IsDedekindDomain
open scoped nonZeroDivisors
variable {A T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing T] [IsDedekindDomain T] [Algebra A T]
  (M : Submonoid A) [IsLocalization M T]

theorem WeilConjectures.PoincareDuality.TraceFK.chartFiniteExtensionOrder_localization (hM : M ≤ A⁰) {K : Type*} [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra T K] [IsScalarTower A T K] [IsFractionRing T K]
    (p : HeightOneSpectrum A) (hp : Disjoint (M : Set A) ↑p.asIdeal) (x : Kˣ) :
    finiteExtensionOrder (chartHeightOneMap M hM p hp : HeightOneSpectrum T) x =
      finiteExtensionOrder p x := by sorry
