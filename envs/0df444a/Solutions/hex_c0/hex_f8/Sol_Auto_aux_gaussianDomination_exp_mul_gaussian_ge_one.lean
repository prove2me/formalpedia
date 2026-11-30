-- Prove2me | solution 1 for Auto.aux_gaussianDomination_exp_mul_gaussian_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:23.690866+00:00
-- url     : https://prove2.me/submissions/d80f8b66-26ab-4db8-a69e-457fa4a6a53a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {z : ℝ} (hz : |z| ≤ 1) :
    1 ≤ Real.exp Real.pi * Auto.gaussian z := by
  have hsqabs : |z| ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg z) (by norm_num)).2 hz
  have hsq : z ^ 2 ≤ 1 := by
    nlinarith [sq_abs z]
  have harg : 0 ≤ Real.pi + (-Real.pi * z ^ 2) := by
    nlinarith [Real.pi_pos]
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (Real.pi + (-Real.pi * z ^ 2)) := Real.exp_le_exp.mpr harg
    _ = Real.exp Real.pi * Auto.gaussian z := by
      rw [Real.exp_add]
      rfl
end Auto
