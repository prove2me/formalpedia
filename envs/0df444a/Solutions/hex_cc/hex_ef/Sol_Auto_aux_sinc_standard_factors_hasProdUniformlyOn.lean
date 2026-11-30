-- Prove2me | solution 1 for Auto.aux_sinc_standard_factors_hasProdUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:49.67829+00:00
-- url     : https://prove2.me/submissions/397b80f2-4910-4700-b7c5-766ab4d76a69

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6b.hex_70.Thm_Auto_aux_sinc_standard_factor_tail
public import Theorems.hex_ed.hex_24.Thm_Auto_aux_standard_factor_tail_summable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (R : ℝ) (hR : 0 ≤ R) :
    HasProdUniformlyOn
      (fun (i : ℕ) (x : ℝ) => Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (fun x => ∏' i, Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (Set.Icc (-R) R) := by
  have h := (aux_standard_factor_tail_summable R).hasProdUniformlyOn_nat_one_add
    (K := Set.Icc (-R) R)
    (f := fun (i : ℕ) (x : ℝ) =>
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1)
    isCompact_Icc
    (by
      filter_upwards [] with i
      intro x hx
      simpa only [Real.norm_eq_abs] using aux_sinc_standard_factor_tail R hR i hx)
    (by
      intro i
      have harg : Continuous (fun x : ℝ =>
          (Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) := by fun_prop
      exact ((Real.continuous_sinc.comp harg).sub continuous_const).continuousOn)
  have hident :
      (fun (i : ℕ) (x : ℝ) =>
        1 + (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1)) =
      (fun (i : ℕ) (x : ℝ) =>
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)) := by
    funext i x
    ring
  have hprodident :
      (fun x : ℝ => tprod (fun i : ℕ =>
        1 + (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) - 1))) =
      (fun x : ℝ => tprod (fun i : ℕ =>
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))) := by
    funext x
    apply tprod_congr
    intro i
    ring
  rw [hident, hprodident] at h
  exact h
end Auto
