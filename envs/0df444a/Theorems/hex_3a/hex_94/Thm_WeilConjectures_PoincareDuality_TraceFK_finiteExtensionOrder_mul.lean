-- Prove2me | Theorems.hex_3a.hex_94.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteExtensionOrder_mul
-- name    : WeilConjectures.PoincareDuality.TraceFK.finiteExtensionOrder_mul
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:56.358722+00:00
-- url     : https://prove2.me/theorems/3a942ccd-7250-5b99-b2be-d69629af70d4
-- title:
--   The order at a height-one prime is additive
-- statement:
--   For a Dedekind domain $A$ with fraction field $K$, a height-one prime $v$ and $x,y\in K^\times$: $\operatorname{ord}_v(xy)=\operatorname{ord}_v(x)+\operatorname{ord}_v(y)$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open scoped WithZero
open Ideal IsDedekindDomain IsLocalRing Module

theorem WeilConjectures.PoincareDuality.TraceFK.finiteExtensionOrder_mul
    {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (x y : Kˣ) :
    finiteExtensionOrder v (x * y) =
      finiteExtensionOrder v x + finiteExtensionOrder v y := by sorry
