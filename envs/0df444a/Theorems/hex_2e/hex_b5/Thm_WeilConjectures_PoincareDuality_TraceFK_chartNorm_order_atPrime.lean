-- Prove2me | Theorems.hex_2e.hex_b5.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_order_atPrime
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:52.860004+00:00
-- url     : https://prove2.me/theorems/2eb5fa13-c724-5731-affd-5a84624a0248
-- title:
--   Orders of norms in an extension of Dedekind domains
-- statement:
--   For an extension of Dedekind domains $B/A$ with fraction fields $L/K$, a height-one prime $p$ of $A$ and $x\in L^\times$, $v_p(N_{L/K}x)=\sum_{q\mid p}f(q/p)\,v_q(x)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open Ideal IsDedekindDomain
open scoped nonZeroDivisors
variable {A B K L : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [IsFractionRing B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime (p : HeightOneSpectrum A) (x : Lˣ) :
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
        (q.1.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q.1 x := by sorry
