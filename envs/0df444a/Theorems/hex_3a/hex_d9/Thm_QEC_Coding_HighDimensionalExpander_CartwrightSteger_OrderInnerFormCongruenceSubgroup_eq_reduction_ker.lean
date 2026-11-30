-- Prove2me | Theorems.hex_3a.hex_d9.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_OrderInnerFormCongruenceSubgroup_eq_reduction_ker
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.OrderInnerFormCongruenceSubgroup_eq_reduction_ker
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:48:45.622227+00:00
-- url     : https://prove2.me/theorems/3ad9f4b0-9517-4efb-a004-572104a4fb15
-- title:
--   Cartwright Steger: Order Inner Form Congruence Subgroup eq reduction ker
-- statement:
--   The Cartwright Steger construction uses the Order Inner Form Congruence Subgroup eq reduction ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L4792-L4801
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L4792-L4801

import Definitions.hex_6b.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_SimpleTransitivity
import Definitions.hex_74.hex_55.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Projective_SpecialLinear
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_bc.hex_b4.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicDivisionAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Definitions.hex_22.hex_00.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_StrongApproximation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups SphericalHecke.LocalTopology Valued

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.OrderInnerFormCongruenceSubgroup_eq_reduction_ker
    (P : BasePrime) (r : Rank) (level : Nat) :
    OrderInnerFormCongruenceSubgroup P r level =
      (orderInnerFormReduction P r level).ker := by sorry
