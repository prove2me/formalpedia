-- Prove2me | Theorems.hex_3e.hex_fa.Thm_DirichletTransform_carlsonEulerPoissonOperator_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonEulerPoissonOperator_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:14:56.982615+00:00
-- url     : https://prove2.me/theorems/3efa7ee6-952d-53f2-a476-015a1283e4dd
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator comp carlson Affine Form
-- statement:
--   Evaluation of the Euler--Poisson operator on a Carlson kernel.  The integral of this
--   expression is the quantity killed by Carlson's integration-by-parts argument in the proof of
--   Theorem 5.4-1.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L239-L251
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L239-L251

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_comp_carlsonAffineForm
    (i j : ι) (b z : ι → ℂ) (u : ι → ℝ)
    {f f' : ℂ → ℂ} {f'' : ℂ} (hf : ∀ w, HasDerivAt f (f' w) w)
    (hf' : HasDerivAt f' f'' (carlsonAffineForm z u)) :
    carlsonEulerPoissonOperator i j b z
        (fun z ↦ f (carlsonAffineForm z u)) =
      (z i - z j) * ((u i : ℂ) * (u j : ℂ) * f'') +
        b i * ((u j : ℂ) * f' (carlsonAffineForm z u)) -
        b j * ((u i : ℂ) * f' (carlsonAffineForm z u)) := by sorry
