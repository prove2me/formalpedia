-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_tendstoUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:58:40.39783+00:00
-- url     : https://prove2.me/submissions/136066c3-e530-4fd1-9110-5f1fbfeac04f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_7e.hex_62.Thm_Auto_aux_sinc_standard_factors_tendstoUniformlyOn
public import Theorems.hex_96.hex_45.Thm_Auto_aux_standardBump_eq_sincTprod
public import Theorems.hex_5b.hex_94.Thm_Auto_aux_standardBump_base_abs_le_three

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
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => standardBumpFinite n x)
      standardBump atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hconv := aux_sinc_standard_factors_tendstoUniformlyOn R hR
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv (ε / 3) (by positivity)] with n hn x hx
  let p : ℝ := ∏' (i : ℕ), Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)
  let q : ℝ := ∏ i ∈ Finset.range n,
    Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)
  have hprod : dist p q < ε / 3 := by
    exact hn x hx
  rw [Real.dist_eq, aux_standardBump_eq_sincTprod,
    aux_standardBumpFinite_eq_sincProduct, ← mul_sub, abs_mul]
  have hbase := aux_standardBump_base_abs_le_three x
  rw [Real.dist_eq] at hprod
  change |aux_intervalIndicatorFourier (3 / 4) x| * |p - q| < ε
  calc
    |aux_intervalIndicatorFourier (3 / 4) x| * |p - q| ≤
        3 * |p - q| :=
      mul_le_mul_of_nonneg_right hbase (abs_nonneg _)
    _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hprod (by norm_num)
    _ = ε := by field_simp
end Auto
