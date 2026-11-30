-- Prove2me | solution 1 for Auto.aux_standardBumpComplexFiniteDensity_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:37:39.582015+00:00
-- url     : https://prove2.me/submissions/38b951fe-2b89-469b-9ee5-e609d9cf6a44

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg
public import Theorems.hex_a4.hex_c6.Thm_Auto_aux_standardBumpFiniteDensity_le_one
public import Theorems.hex_dd.hex_81.Thm_Auto_aux_standardBumpComplexConvolution_coe
public import Theorems.hex_bf.hex_73.Thm_Auto_aux_standardBumpComplexIntervalDensity_coe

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
    aux_standardBumpComplexFiniteDensity n x = (aux_standardBumpFiniteDensity n x : ℂ) := by
  induction n generalizing x with
  | zero =>
      by_cases hx : x ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) <;>
        simp [aux_standardBumpComplexFiniteDensity, aux_standardBumpFiniteDensity,
          aux_standardBumpComplexIntervalIndicator, aux_standardBumpBaseDensity, hx]
  | succ n ih =>
      rw [aux_standardBumpComplexFiniteDensity, aux_standardBumpFiniteDensity]
      have hF : aux_standardBumpComplexFiniteDensity n =
          fun t : ℝ => (aux_standardBumpFiniteDensity n t : ℂ) := by
        funext t
        exact ih t
      have hG : (fun t : ℝ => (2 * aux_standardBumpRadius n : ℂ)⁻¹ *
          aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius n) t) =
          fun t : ℝ => (aux_standardBumpIntervalDensity (aux_standardBumpRadius n) t : ℂ) := by
        funext t
        exact aux_standardBumpComplexIntervalDensity_coe _ _
      rw [hF, hG]
      exact aux_standardBumpComplexConvolution_coe _ _
        (aux_standardBumpFiniteDensity_integrable n)
        (aux_standardBumpIntervalDensity_integrable _)
        (aux_standardBumpFiniteDensity_nonneg n)
        (aux_standardBumpFiniteDensity_le_one n) x
end Auto
