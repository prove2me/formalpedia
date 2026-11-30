-- Prove2me | Theorems.hex_3d.hex_d8.Thm_DirichletTransform_eval_carlsonPowerPolynomial_affine
-- name    : DirichletTransform.eval_carlsonPowerPolynomial_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:02:02.94475+00:00
-- url     : https://prove2.me/theorems/3dd8b04a-49c2-55ec-a106-ba3a65b7566b
-- title:
--   Dirichlet Transform: eval carlson Power Polynomial affine
-- statement:
--   Evaluation of a translated and scaled Carlson power kernel gives the corresponding
--   binomial power.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L65-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L65-L69

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eval_carlsonPowerPolynomial_affine (n : ℕ) (a t : ℂ) (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    (carlsonPowerPolynomial n (fun i ↦ a * z i + t)).eval (fun i ↦ (u i : ℂ)) =
      (a * carlsonAffineForm z u + t) ^ n := by sorry
