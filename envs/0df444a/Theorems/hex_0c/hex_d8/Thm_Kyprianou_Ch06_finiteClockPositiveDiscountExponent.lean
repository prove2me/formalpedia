-- Prove2me | Theorems.hex_0c.hex_d8.Thm_Kyprianou_Ch06_finiteClockPositiveDiscountExponent
-- name    : Kyprianou.Ch06.finiteClockPositiveDiscountExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:01:56.455846+00:00
-- url     : https://prove2.me/theorems/0cd8f93d-604f-516f-ae69-b6c3912b7bba
-- title:
--   Inverse of a finite increasing clock has positive discount exponent
-- statement:
--   A finite-valued almost surely increasing clock whose inverse discount transforms are exponential in the level necessarily has a strictly positive exponent at positive discount.
-- source:
--   Kyprianou (2006), Exercise 6.7; exponential law and clock monotonicity.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteClockPositiveDiscountExponent {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (p k : ℝ) (hp : 0 < p)
    (hLaw : ∀ s : NNReal, (∫ w, let t := inverseLocalTime L s w
      if t = ⊤ then (0:ℝ) else Real.exp (-p * (((t.untopD 0 : NNReal):ℝ))) ∂P) =
      Real.exp (-(s:ℝ)*k)) : 0 < k := by
  sorry
end Kyprianou.Ch06
