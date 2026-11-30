-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexFiniteDensity_eq_standardBumpFinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:42:51.55215+00:00
-- url     : https://prove2.me/submissions/3b16f965-350c-4995-bec2-0bd23f14ead9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_94.hex_96.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator
public import Theorems.hex_56.hex_55.Thm_Auto_aux_fourier_standardBumpComplexIntervalDensity_factor
public import Theorems.hex_93.hex_57.Thm_Auto_aux_fourier_standardBumpComplexFiniteDensity_product

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    𝓕 (aux_standardBumpComplexFiniteDensity n) x = (standardBumpFinite n x : ℂ) := by
  rw [aux_fourier_standardBumpComplexFiniteDensity_product,
    aux_fourier_standardBumpComplexIntervalIndicator (3 / 4) x (by norm_num)]
  have hprod :
      (∏ i ∈ Finset.range n,
        𝓕 (fun t : ℝ => (2 * aux_standardBumpRadius i : ℂ)⁻¹ *
          aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius i) t) x) =
      ∏ i ∈ Finset.range n,
        (Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i) : ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact aux_fourier_standardBumpComplexIntervalDensity_factor i x
  rw [hprod, aux_standardBumpFinite_eq_sincProduct]
  norm_cast
end Auto
