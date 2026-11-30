-- Prove2me | Theorems.hex_0f.hex_58.Thm_DirichletTransform_regCarlsonLSlit_unique
-- name    : DirichletTransform.regCarlsonLSlit_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:35:14.163688+00:00
-- url     : https://prove2.me/theorems/0f58f1f3-e537-553a-af90-09832ea81dcb
-- title:
--   Dirichlet Transform: reg Carlson LSlit unique
-- statement:
--   The singleton convention, including the reciprocal Gamma regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L100-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L100-L104

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_unique [Unique ι] (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b z = (z default ^ t * log (z default)) / Gamma (b default) := by sorry
