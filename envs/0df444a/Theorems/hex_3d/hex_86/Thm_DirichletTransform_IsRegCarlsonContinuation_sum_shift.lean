-- Prove2me | Theorems.hex_3d.hex_86.Thm_DirichletTransform_IsRegCarlsonContinuation_sum_shift
-- name    : DirichletTransform.IsRegCarlsonContinuation.sum_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:50.901204+00:00
-- url     : https://prove2.me/theorems/3d868eb7-2b04-5d09-89f8-cb13b7a4508b
-- title:
--   Is Reg Carlson Continuation: sum shift
-- statement:
--   Entire-parameter version of Carlson's relation 5.6-1(4).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L35-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L35-L49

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

theorem DirichletTransform.IsRegCarlsonContinuation.sum_shift {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G)
    (hf : ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ ι))
    (b : ι → ℂ) : G b = ∑ i, b i * G (addDirichletUnit b i) := by sorry
