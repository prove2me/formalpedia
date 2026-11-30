-- Prove2me | Theorems.hex_15.hex_54.Thm_DirichletTransform_mellinConvergent_carlsonRayProduct
-- name    : DirichletTransform.mellinConvergent_carlsonRayProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:19.214088+00:00
-- url     : https://prove2.me/theorems/15548a9e-d449-5ec4-ae96-2108beaf60d4
-- title:
--   Dirichlet Transform: mellin Convergent carlson Ray Product
-- statement:
--   Absolute convergence of the Mellin integral of a ray product in its natural strip.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L86-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L86-L110

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mellinConvergent_carlsonRayProduct (c : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {a : ℂ}
    (ha : 0 < a.re) (ha' : a.re + (∑ i, c i).re < 0) :
    MellinConvergent (carlsonRayProduct c z) a := by sorry
