-- Prove2me | Theorems.hex_39.hex_ee.Thm_DirichletTransform_TwoVariable_regLContinued_neg_one_one_one
-- name    : DirichletTransform.TwoVariable.regLContinued_neg_one_one_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:29.687253+00:00
-- url     : https://prove2.me/theorems/39eee471-1bc5-5b04-a9a4-d704e2e48dea
-- title:
--   Two Variable: reg LContinued neg one one one
-- statement:
--   The elementary divided-logarithm formula of Carlson (1987), (8.8).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L100-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L100-L104

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regLContinued_neg_one_one_one (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hxy : x ≠ y) :
    regLContinued (-1) 1 1 x y hz = (log x ^ 2 - log y ^ 2) / (2 * (x - y)) := by sorry
