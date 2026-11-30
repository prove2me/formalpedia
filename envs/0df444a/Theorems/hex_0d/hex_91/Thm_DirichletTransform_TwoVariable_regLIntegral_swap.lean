-- Prove2me | Theorems.hex_0d.hex_91.Thm_DirichletTransform_TwoVariable_regLIntegral_swap
-- name    : DirichletTransform.TwoVariable.regLIntegral_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:09.603514+00:00
-- url     : https://prove2.me/theorems/0d9188a3-3549-5701-b156-90dbb111b007
-- title:
--   Two Variable: reg LIntegral swap
-- statement:
--   Symmetry exchanges the two parameters together with their nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L42-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L42-L45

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

theorem DirichletTransform.TwoVariable.regLIntegral_swap (t b₀ b₁ x y : ℂ) :
    regLIntegral t b₀ b₁ x y = regLIntegral t b₁ b₀ y x := by sorry
