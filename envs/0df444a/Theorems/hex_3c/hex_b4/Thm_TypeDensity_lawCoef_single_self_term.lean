-- Prove2me | Theorems.hex_3c.hex_b4.Thm_TypeDensity_lawCoef_single_self_term
-- name    : TypeDensity.lawCoef_single_self_term
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:25:24.276039+00:00
-- url     : https://prove2.me/theorems/3cb43d65-5318-48ed-afcd-4cc7bf3e48bb
-- title:
--   The self-pattern term of the recursion of `S(a;n)` (`n ≥ 2`) is `q^{-tri n} · q · F_{S(a;n)}`.
-- statement:
--   The self-pattern term of the recursion of `S(a;n)` (`n ≥ 2`) is `q^{-tri n} · q · F_{S(a;n)}`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L993-L1043

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_4d.hex_de.Thm_TypeDensity_lawCoef_single_term
import Theorems.hex_d5.hex_ab.Thm_TypeDensity_rational_divisorProbability_single
import Theorems.hex_46.hex_7e.Thm_TypeDensity_selfPattern_single_iff
import Theorems.hex_aa.hex_29.Thm_TypeDensity_Expr_rational_add
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_76.hex_17.Thm_TypeDensity_rational_divisorCount
import Theorems.hex_3a.hex_3e.Thm_TypeDensity_adamsCoef_one
import Theorems.hex_c4.hex_59.Thm_TypeDensity_scalar_mul
import Theorems.hex_ee.hex_99.Thm_TypeDensity_qpow_one
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.lawCoef_single_self_term (a n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (P : TangentPattern (State.single a n).degree) (hP : Allowed (State.single a n) P)
    (hself : SelfPattern (State.single a n) P) :
    lawCoef (lawScale (.mul (tangentCount (State.single a n) P)
        (divisorProbability (State.single a n) P.d.val))
        (lawProd ((children (State.single a n) P).map fun z ↦ lawDescend z.1 (stateLaw z.2)))) =
        qpow (-(tri n : ℤ)) * (qpow 1 * lawCoef (stateLaw (State.single a n))) := by sorry
