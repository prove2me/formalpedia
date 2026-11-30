-- Prove2me | Theorems.hex_37.hex_9b.Thm_DirichletTransform_regCarlsonLSlit_option_zero
-- name    : DirichletTransform.regCarlsonLSlit_option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:35:14.378377+00:00
-- url     : https://prove2.me/theorems/379b0792-839f-5d6b-a714-7aeaa7670af5
-- title:
--   Dirichlet Transform: reg Carlson LSlit option zero
-- statement:
--   A zero parameter and its node may be deleted if at least one node remains.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L44-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L44-L59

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

theorem DirichletTransform.regCarlsonLSlit_option_zero [Nonempty ι] (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = 0) {z : Option ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b z = regCarlsonLSlit t (b ∘ some) (z ∘ some) := by sorry
