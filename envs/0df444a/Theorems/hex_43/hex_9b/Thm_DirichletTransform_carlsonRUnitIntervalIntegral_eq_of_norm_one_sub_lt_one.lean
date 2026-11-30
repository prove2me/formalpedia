-- Prove2me | Theorems.hex_43.hex_9b.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_of_norm_one_sub_lt_one
-- name    : DirichletTransform.carlsonRUnitIntervalIntegral_eq_of_norm_one_sub_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:26:45.635355+00:00
-- url     : https://prove2.me/theorems/439b49f5-ed23-5183-bb57-2c1092a9a2ce
-- title:
--   Dirichlet Transform: carlson RUnit Interval Integral eq of norm one sub lt one
-- statement:
--   Carlson's single-integral identity in the polydisc centered at the all-one variable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Series.lean#L249-L284
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Series.lean#L249-L284

module
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRUnitIntervalIntegral_eq_of_norm_one_sub_lt_one
    {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent)
    (hz : ∀ i, ‖1 - z i‖ < 1) :
    carlsonRUnitIntervalIntegral a a' b z =
      betaIntegral a a' * carlsonRIntegral (-a) b z := by sorry
