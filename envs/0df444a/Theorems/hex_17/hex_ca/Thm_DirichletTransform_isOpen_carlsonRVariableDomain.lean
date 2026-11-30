-- Prove2me | Theorems.hex_17.hex_ca.Thm_DirichletTransform_isOpen_carlsonRVariableDomain
-- name    : DirichletTransform.isOpen_carlsonRVariableDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:47.938534+00:00
-- url     : https://prove2.me/theorems/17ca8d28-48ea-4615-bed9-bcdefa257488
-- title:
--   Dirichlet Transform: is Open carlson RVariable Domain
-- statement:
--   Carlson's right-half-plane variable domain is open.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L37-L41
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L37-L41

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isOpen_carlsonRVariableDomain : IsOpen (carlsonRVariableDomain : Set (ι → ℂ)) := by sorry
