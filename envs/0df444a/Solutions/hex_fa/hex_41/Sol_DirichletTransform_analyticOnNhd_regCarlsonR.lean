-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:08:25.74731+00:00
-- url     : https://prove2.me/submissions/1200a5a8-01ad-49b6-8751-c2ac988273c9

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Theorems.hex_82.hex_f0.Thm_DirichletTransform_analyticOnNhd_regDirichletMvPolynomialTransform


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonR n z) Set.univ :=
  analyticOnNhd_regDirichletMvPolynomialTransform (carlsonPowerPolynomial n z)
end DirichletTransform
