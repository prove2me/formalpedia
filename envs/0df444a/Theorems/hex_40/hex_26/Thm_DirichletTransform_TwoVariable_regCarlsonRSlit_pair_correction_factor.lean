-- Prove2me | Theorems.hex_40.hex_26.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_correction_factor
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_correction_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:07:47.132236+00:00
-- url     : https://prove2.me/theorems/4026a9f5-5e68-5fba-af5b-e9d7071fd06f
-- title:
--   Two Variable: reg Carlson RSlit pair correction factor
-- statement:
--   The R-correction in (3.10) has a squared node-difference factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L43-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L43-L53

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_correction_factor (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    -regCarlsonRSlit (t + 1) (pair u v) (pair x y) +
        (x + y) * regCarlsonRSlit t (pair u v) (pair x y) -
        x * y * regCarlsonRSlit (t - 1) (pair u v) (pair x y) =
      u * v * (x - y) ^ 2 * regCarlsonRSlit (t - 1) (pair (u + 1) (v + 1)) (pair x y) := by sorry
