-- Prove2me | solution 1 for SYK.GaussianChaos.coordDeriv_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:55.982272+00:00
-- url     : https://prove2.me/submissions/eac3e0e1-5ac8-47b7-a47b-b0d1477875d6

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i : ι) {f h : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (g : ι → ℝ) :
    coordDeriv i (fun x => f x * h x) g =
      coordDeriv i f g * h g + f g * coordDeriv i h g := by
  rw [coordDeriv_eq_fderiv i (hf.mul hh),
    coordDeriv_eq_fderiv i hf, coordDeriv_eq_fderiv i hh,
    fderiv_fun_mul (hf.differentiable (by norm_num) g)
      (hh.differentiable (by norm_num) g)]
  simp [smul_eq_mul]
  ring
end SYK.GaussianChaos
