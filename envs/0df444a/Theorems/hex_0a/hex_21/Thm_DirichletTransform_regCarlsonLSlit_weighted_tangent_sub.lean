-- Prove2me | Theorems.hex_0a.hex_21.Thm_DirichletTransform_regCarlsonLSlit_weighted_tangent_sub
-- name    : DirichletTransform.regCarlsonLSlit_weighted_tangent_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:34:34.811764+00:00
-- url     : https://prove2.me/theorems/0a21bb61-1004-5e79-bca1-6a97670878ac
-- title:
--   Dirichlet Transform: reg Carlson LSlit weighted tangent sub
-- statement:
--   Carlson (1987), (3.8), on the full slit domain. The undivided identity
--   includes coincident nodes and equal indices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L155-L162
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L155-L162

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_weighted_tangent_sub (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    ((∑ k, b k) + t - 1) * (z i - z j) * regCarlsonLSlit t b z +
      z j * regCarlsonLSlit t (b - Pi.single i 1) z -
      z i * regCarlsonLSlit t (b - Pi.single j 1) z +
      (z i - z j) * regCarlsonRSlit t b z = 0 := by sorry
