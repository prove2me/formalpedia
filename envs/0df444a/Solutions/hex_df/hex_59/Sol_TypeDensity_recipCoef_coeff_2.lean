-- Prove2me | solution 2 for TypeDensity.recipCoef_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:37.429534+00:00
-- url     : https://prove2.me/submissions/a3ef86cf-f9b7-4d5e-b8da-29b242990277

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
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
theorem solution (x : Coef) (σ : FactorType) :
    (recipCoef x).coeff σ = recipRat (x.coeff σ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
