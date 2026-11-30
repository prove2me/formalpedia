-- Prove2me | Theorems.hex_24.hex_9a.Thm_DirichletTransform_IsRegCarlsonContinuation_tangent_sub
-- name    : DirichletTransform.IsRegCarlsonContinuation.tangent_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:07.498825+00:00
-- url     : https://prove2.me/theorems/249ac912-d037-55ac-8a01-255c1ed17d2a
-- title:
--   Is Reg Carlson Continuation: tangent sub
-- statement:
--   Carlson's backward-shift relation 5.6-2, in entire regularized form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L78-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L78-L98

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
set_option autoImplicit true
@[expose] public section
open Complex Set MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.tangent_sub
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {z : ι → ℂ} (hz : range z ⊆ Ω) {G D : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hD : IsRegCarlsonContinuation (deriv f) z D)
    (b : ι → ℂ) (i j : ι) :
    (z i - z j) * D b = G (b - Pi.single j 1) - G (b - Pi.single i 1) := by sorry
