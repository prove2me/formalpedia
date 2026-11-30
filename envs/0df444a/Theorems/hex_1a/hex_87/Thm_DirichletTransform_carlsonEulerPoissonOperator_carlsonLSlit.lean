-- Prove2me | Theorems.hex_1a.hex_87.Thm_DirichletTransform_carlsonEulerPoissonOperator_carlsonLSlit
-- name    : DirichletTransform.carlsonEulerPoissonOperator_carlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:45.812426+00:00
-- url     : https://prove2.me/theorems/1a877547-678d-540a-9b59-76431fbdfb38
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator carlson LSlit
-- statement:
--   The ordinary normalization satisfies the same homogeneous PDE wherever it represents
--   the ordinary function; the identity also holds for Lean's totalization at Gamma poles.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L104-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L104-L110

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_carlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (carlsonLSlit t b) = 0 := by sorry
