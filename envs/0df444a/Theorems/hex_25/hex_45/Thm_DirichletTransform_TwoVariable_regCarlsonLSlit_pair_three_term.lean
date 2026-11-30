-- Prove2me | Theorems.hex_25.hex_45.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_three_term
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:14:39.094462+00:00
-- url     : https://prove2.me/theorems/2545ccfd-a94e-58e0-8237-7a76078dab85
-- title:
--   Two Variable: reg Carlson LSlit pair three term
-- statement:
--   The first equality of Carlson (1987), (3.10), including its R-correction.
--   The further factored and mixed-node-derivative forms are separate statements.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L19-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L19-L48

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

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    (u + v + t) * regCarlsonLSlit (t + 1) (pair u v) (pair x y) -
      ((u + t) * x + (v + t) * y) * regCarlsonLSlit t (pair u v) (pair x y) +
      t * x * y * regCarlsonLSlit (t - 1) (pair u v) (pair x y) =
      -regCarlsonRSlit (t + 1) (pair u v) (pair x y) +
        (x + y) * regCarlsonRSlit t (pair u v) (pair x y) -
        x * y * regCarlsonRSlit (t - 1) (pair u v) (pair x y) := by sorry
