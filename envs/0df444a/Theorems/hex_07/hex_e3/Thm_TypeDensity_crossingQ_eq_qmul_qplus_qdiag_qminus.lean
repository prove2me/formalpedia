-- Prove2me | Theorems.hex_07.hex_e3.Thm_TypeDensity_crossingQ_eq_qmul_qplus_qdiag_qminus
-- name    : TypeDensity.crossingQ_eq_qmul_qplus_qdiag_qminus
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:32:14.73634+00:00
-- url     : https://prove2.me/theorems/07e3cd2b-699d-429b-b199-9c3d38ba1033
-- title:
--   **Crossing factorization.** `U_{a,b} = U_{a+b,b}⁺ · J(P_{a+b}) · U_{a,a+b}⁻`, where `J` is the diagonal substitution and `P_{a+b} = eulerSer (-1) (a+b)`.
-- statement:
--   **Crossing factorization.** `U_{a,b} = U_{a+b,b}⁺ · J(P_{a+b}) · U_{a,a+b}⁻`, where `J` is the diagonal substitution and `P_{a+b} = eulerSer (-1) (a+b)`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L833-L850

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_91.hex_cf.Thm_TypeDensity_state_law_unfold
import Theorems.hex_c4.hex_07.Thm_TypeDensity_chooseTwo_add
import Theorems.hex_57.hex_eb.Thm_TypeDensity_qpow_zero
import Theorems.hex_45.hex_be.Thm_TypeDensity_X_sub_one_mul_crossingWeight
import Theorems.hex_39.hex_5e.Thm_TypeDensity_qmul_qplus_qdiag_qminus_apply
import Theorems.hex_06.hex_f2.Thm_TypeDensity_patternSum_eq_of_le
import Theorems.hex_65.hex_b6.Thm_TypeDensity_lawCoef_exitLaw_crossing
import Theorems.hex_a9.hex_1b.Thm_TypeDensity_lawCoef_stateLaw_crossing_comm
import Theorems.hex_85.hex_94.Thm_TypeDensity_crossingQ_zero_zero
import Theorems.hex_d4.hex_2e.Thm_TypeDensity_coeff_eulerSer
import Theorems.hex_84.hex_14.Thm_TypeDensity_sum_triple_reindex
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_e5.hex_3b.Thm_TypeDensity_Expr_rational_inv
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_e1.hex_06.Thm_TypeDensity_coeff_zero_eulerSer
import Theorems.hex_5d.hex_03.Thm_TypeDensity_Expr_rational_pow
import Theorems.hex_57.hex_02.Thm_TypeDensity_rational_eminusOne
import Theorems.hex_c4.hex_59.Thm_TypeDensity_scalar_mul
import Theorems.hex_58.hex_72.Thm_TypeDensity_scalar_one
import Theorems.hex_54.hex_85.Thm_TypeDensity_QPositive_qmul
import Theorems.hex_c4.hex_eb.Thm_TypeDensity_QPositive_qplus
import Theorems.hex_ad.hex_0c.Thm_TypeDensity_QPositive_qminus
import Theorems.hex_99.hex_4c.Thm_TypeDensity_qPositive_qdiag
import Theorems.hex_f1.hex_4b.Thm_TypeDensity_qmul_zero_zero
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

theorem TypeDensity.crossingQ_eq_qmul_qplus_qdiag_qminus (a b c h : ℕ) (ha : 0 < a) (hb : 0 < b) :
    crossingQ a b c h = qmul (qmul (qplus (crossingQ (a + b) b)) (qdiag (eulerSer (-1) (a + b))))
        (qminus (crossingQ a (a + b))) c h := by sorry
