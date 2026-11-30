-- Prove2me | Theorems.hex_45.hex_e8.Thm_TypeDensity_SCongr_dilate
-- name    : TypeDensity.SCongr.dilate
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:02:22.876959+00:00
-- url     : https://prove2.me/theorems/45e86ef8-718e-44b8-9512-6d59de9a48a4
-- title:
--   The dilation preserves congruence through degree `n`.
-- statement:
--   The dilation preserves congruence through degree `n`.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L635-L638

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_63.hex_fa.Thm_TypeDensity_coeff_dilate
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.SCongr.dilate {n : ℕ} {f g : Ser} (h : SCongr n f g) :
    SCongr n (TypeDensity.dilate f) (TypeDensity.dilate g) := by sorry
