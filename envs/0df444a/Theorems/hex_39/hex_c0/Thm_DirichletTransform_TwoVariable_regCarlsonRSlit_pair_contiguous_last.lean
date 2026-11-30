-- Prove2me | Theorems.hex_39.hex_c0.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_contiguous_last
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_contiguous_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:06:16.737877+00:00
-- url     : https://prove2.me/theorems/39c06bb4-b927-56ff-b27d-e26fa89c9bb2
-- title:
--   Two Variable: reg Carlson RSlit pair contiguous last
-- statement:
--   The companion contiguous relation, raising the second parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L30-L40
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L30-L40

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

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_contiguous_last (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    v * (x - y) * regCarlsonRSlit t (pair u (v + 1)) (pair x y) =
      x * regCarlsonRSlit t (pair u v) (pair x y) -
        regCarlsonRSlit (t + 1) (pair u v) (pair x y) := by sorry
