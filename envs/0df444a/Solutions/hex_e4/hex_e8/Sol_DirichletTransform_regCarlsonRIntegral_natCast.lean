-- Prove2me | solution 1 for DirichletTransform.regCarlsonRIntegral_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:23:20.89178+00:00
-- url     : https://prove2.me/submissions/5ed0e106-fa34-44ce-99d5-78b4fba1ed4d

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonRIntegral (n : ℂ) b z = regCarlsonR n z b := by
  rw [regCarlsonRIntegral, ← regCarlsonDirichletAverage_pow n z hb]
  congr 2
  funext w
  exact cpow_natCast w n
end DirichletTransform
