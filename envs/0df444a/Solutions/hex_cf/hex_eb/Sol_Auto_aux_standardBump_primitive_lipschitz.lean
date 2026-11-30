-- Prove2me | solution 1 for Auto.aux_standardBump_primitive_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:53.764412+00:00
-- url     : https://prove2.me/submissions/e5ed3783-aea9-4812-810d-c926c5c43153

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
theorem _root_.solution
    (f : ℝ → ℝ) (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∀ x y : ℝ, |(∫ t : ℝ in 0..x, f t) - (∫ t : ℝ in 0..y, f t)| ≤ |x - y| := by
  intro x y
  rcases le_total x y with hxy | hyx
  · have hright : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable f volume 0 x from hf.intervalIntegrable)
      (show IntervalIntegrable f volume x y from hf.intervalIntegrable)
    have hident :
        (∫ t : ℝ in 0..y, f t) - (∫ t : ℝ in 0..x, f t) =
          ∫ t : ℝ in x..y, f t := by
      linarith
    rw [abs_sub_comm, hident,
      abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun z _ => h0 z), hright]
    calc
      ∫ t : ℝ in x..y, f t ≤ ∫ t : ℝ in x..y, (1 : ℝ) := by
        apply intervalIntegral.integral_mono hxy
        · exact hf.intervalIntegrable
        · exact intervalIntegrable_const
        · intro z
          exact h1 z
      _ = y - x := by simp
      _ = y - x := by ring
  · have hright : |x - y| = x - y := by
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable f volume 0 y from hf.intervalIntegrable)
      (show IntervalIntegrable f volume y x from hf.intervalIntegrable)
    have hident :
        (∫ t : ℝ in 0..x, f t) - (∫ t : ℝ in 0..y, f t) =
          ∫ t : ℝ in y..x, f t := by
      linarith
    rw [hident,
      abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun z _ => h0 z), hright]
    calc
      ∫ t : ℝ in y..x, f t ≤ ∫ t : ℝ in y..x, (1 : ℝ) := by
        apply intervalIntegral.integral_mono hyx
        · exact hf.intervalIntegrable
        · exact intervalIntegrable_const
        · intro z
          exact h1 z
      _ = x - y := by simp
      _ = x - y := by ring
end Auto
