-- Prove2me | Theorems.hex_38.hex_16.Thm_TypeDensity_qcongr_crossingQ_mul_qdagger
-- name    : TypeDensity.qcongr_crossingQ_mul_qdagger
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:38:58.225225+00:00
-- url     : https://prove2.me/theorems/38161fb7-d827-48de-a5e0-064c7672e539
-- title:
--   If `G_b ≡ S(B_bᵛ)` through degree `M` for all `b > 0`, then `U_{a,b}` is unitary, `U_{a,b} U_{a,b}† ≡ 1`, through total contact degree `2M + 1`.
-- statement:
--   If `G_b ≡ S(B_bᵛ)` through degree `M` for all `b > 0`, then `U_{a,b}` is unitary, `U_{a,b} U_{a,b}† ≡ 1`, through total contact degree `2M + 1`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L852-L898

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_57.hex_eb.Thm_TypeDensity_qpow_zero
import Theorems.hex_f6.hex_f5.Thm_TypeDensity_QCongr_mono
import Theorems.hex_f1.hex_93.Thm_TypeDensity_QCongr_trans
import Theorems.hex_1d.hex_95.Thm_TypeDensity_QCongr_qmul
import Theorems.hex_8d.hex_2a.Thm_TypeDensity_qplus_qmul
import Theorems.hex_bd.hex_fb.Thm_TypeDensity_qminus_qmul
import Theorems.hex_81.hex_b7.Thm_TypeDensity_qone_qmul
import Theorems.hex_d5.hex_83.Thm_TypeDensity_qcongr_qplus_qone
import Theorems.hex_9f.hex_5b.Thm_TypeDensity_qcongr_qminus_qone
import Theorems.hex_85.hex_94.Thm_TypeDensity_crossingQ_zero_zero
import Theorems.hex_07.hex_e3.Thm_TypeDensity_crossingQ_eq_qmul_qplus_qdiag_qminus
import Theorems.hex_bf.hex_6c.Thm_TypeDensity_dilate_recipSer_eulerSer_mul_scongr_one
import Theorems.hex_54.hex_85.Thm_TypeDensity_QPositive_qmul
import Theorems.hex_b7.hex_2e.Thm_TypeDensity_QPositive_qdagger
import Theorems.hex_f1.hex_4b.Thm_TypeDensity_qmul_zero_zero
import Theorems.hex_68.hex_d1.Thm_TypeDensity_qdagger_qmul
import Theorems.hex_84.hex_fa.Thm_TypeDensity_qdagger_qplus
import Theorems.hex_a5.hex_c4.Thm_TypeDensity_qdagger_qminus
import Theorems.hex_40.hex_5b.Thm_TypeDensity_qmul_assoc
import Theorems.hex_bd.hex_39.Thm_TypeDensity_qcongr_qdiag_mul_qdagger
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

theorem TypeDensity.qcongr_crossingQ_mul_qdagger (M : ℕ) (hS : ∀ a : ℕ, 0 < a →
    SCongr M (eulerSer 0 a) (dilate (recipSer (clusterSer a)))) (j : ℕ) (hj : j ≤ 2 * M + 1)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    QCongr j (qmul (crossingQ a b) (qdagger (crossingQ a b))) qone := by sorry
