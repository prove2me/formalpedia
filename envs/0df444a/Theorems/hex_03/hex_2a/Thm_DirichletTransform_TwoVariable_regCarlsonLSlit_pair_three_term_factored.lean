-- Prove2me | Theorems.hex_03.hex_2a.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_three_term_factored
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_factored
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:35.696148+00:00
-- url     : https://prove2.me/theorems/032ab9a1-6a59-546f-9e92-70d3f1d6daed
-- title:
--   Two Variable: reg Carlson LSlit pair three term factored
-- statement:
--   The factored equality in Carlson (1987), (3.10), with all Gamma factors cleared.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L51-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L51-L58

module
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_f5.hex_9f.Def_Carlson_TwoVariable_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_factored (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    (u + v + t) * regCarlsonLSlit (t + 1) (pair u v) (pair x y) -
      ((u + t) * x + (v + t) * y) * regCarlsonLSlit t (pair u v) (pair x y) +
      t * x * y * regCarlsonLSlit (t - 1) (pair u v) (pair x y) =
      u * v * (x - y) ^ 2 * regCarlsonRSlit (t - 1) (pair (u + 1) (v + 1)) (pair x y) := by sorry
