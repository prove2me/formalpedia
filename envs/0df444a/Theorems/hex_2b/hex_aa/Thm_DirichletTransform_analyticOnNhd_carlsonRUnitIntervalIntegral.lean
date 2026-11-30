-- Prove2me | Theorems.hex_2b.hex_aa.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral
-- name    : DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:09.306422+00:00
-- url     : https://prove2.me/theorems/2baad8e2-682e-5391-8f5a-2351f6e9bee9
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RUnit Interval Integral
-- statement:
--   The right-half-plane restriction of the slit-plane analyticity theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L223-L228
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L223-L228

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral
    (a a' : ℂ) (b : ι → ℂ) (ha : 0 < a.re) (ha' : 0 < a'.re) :
    AnalyticOnNhd ℂ (carlsonRUnitIntervalIntegral a a' b)
      carlsonRVariableDomain := by sorry
