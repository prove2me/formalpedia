-- Prove2me | Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
-- name    : DirichletTransform.carlsonRVariableDomain_subset_slitDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:02.178384+00:00
-- url     : https://prove2.me/theorems/30b7e8dd-1209-4c28-a81b-d46b17906c69
-- title:
--   Dirichlet Transform: carlson RVariable Domain subset slit Domain
-- statement:
--   The Dirichlet Transform construction uses the carlson RVariable Domain subset slit Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L25-L27
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L25-L27

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.carlsonRVariableDomain_subset_slitDomain :
    (carlsonRVariableDomain : Set (ι → ℂ)) ⊆ carlsonRSlitDomain := by sorry
